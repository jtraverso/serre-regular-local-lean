module

public import Mathlib
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

@[expose] public section

namespace E11Paper1

open IsLocalRing
open scoped Pointwise nonZeroDivisors

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

private theorem maximalIdeal_quotient_eq_map {A : Type*} [CommRing A] [IsLocalRing A]
    (I : Ideal A) [Nontrivial (A ⧸ I)] [IsLocalRing (A ⧸ I)] :
    maximalIdeal (A ⧸ I) = (maximalIdeal A).map (Ideal.Quotient.mk I) := by
  have hI : I ≤ maximalIdeal A := le_maximalIdeal (Ideal.Quotient.nontrivial_iff.mp ‹_›)
  haveI : ((maximalIdeal A).map (Ideal.Quotient.mk I)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  exact (IsLocalRing.eq_maximalIdeal this).symm

/-- A finite generating family of size `spanFinrank` for a finitely generated ideal. -/
private theorem exists_fin_span_eq_spanFinrank {R : Type*} [CommRing R] (I : Ideal R) (hI : I.FG) :
    ∃ z : Fin I.spanFinrank → R, Ideal.span (Set.range z) = I := by
  obtain ⟨s, hcard, hspan⟩ := Submodule.FG.exists_span_set_encard_eq_spanFinrank hI
  have hfin : s.Finite := Set.finite_of_encard_eq_coe hcard
  letI := hfin.fintype
  have hc : Fintype.card s = I.spanFinrank :=
    ENat.natCast_inj.mp ((Set.coe_fintypeCard (s := s)).trans hcard)
  let e := Fintype.equivFinOfCardEq hc
  refine ⟨fun j => (e.symm j : R), ?_⟩
  have hr : Set.range (fun j => (e.symm j : R)) = s := by
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩; exact (e.symm j).2
    · intro hx; exact ⟨e ⟨x, hx⟩, by simp⟩
  rw [hr]; exact hspan

/-- If a local Noetherian ring is not a field and has zero socle, it has a
nonzero divisor in the maximal ideal outside its square. -/
theorem exists_regular_minimal_parameter_of_zero_socle
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (hfield : ¬ IsField R)
    (hsocle : ∀ a : R, (∀ b ∈ maximalIdeal R, b * a = 0) → a = 0) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ x ∈ R⁰ := by
  classical
  let m := maximalIdeal R
  have hsq : ¬ m ≤ m ^ 2 := by
    intro hm
    apply hfield
    apply isField_iff_maximalIdeal_eq.mpr
    apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m _
      (IsNoetherian.noetherian _)
    · rw [Ideal.smul_eq_mul, ← pow_two]; exact hm
    · rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]
  have hassoc : ∀ p ∈ associatedPrimes R R, ¬ m ≤ p := by
    intro p hp hm
    obtain ⟨hprime, a, rfl⟩ := (isAssociatedPrime_iff.mp hp)
    have ha : a = 0 := hsocle a (fun b hb => by
      have h := hm hb
      rwa [Submodule.mem_colon_singleton, Submodule.mem_bot, smul_eq_mul] at h)
    apply hprime.ne_top
    simp [ha]
  have hfin := associatedPrimes.finite R R
  let s : Finset (Option (Ideal R)) := insert none (hfin.toFinset.image some)
  let f : Option (Ideal R) → Ideal R := fun o => o.elim (m ^ 2) id
  have hprime : ∀ i ∈ s, i ≠ none → i ≠ none → (f i).IsPrime := by
    intro i hi hne _
    simp only [s, Finset.mem_insert, Finset.mem_image, Set.Finite.mem_toFinset] at hi
    rcases hi with rfl | ⟨p, hp, rfl⟩
    · exact absurd rfl hne
    · exact hp.1
  have hnot : ¬ ((m : Set R) ⊆ ⋃ i ∈ (s : Set (Option (Ideal R))), (f i : Set R)) := by
    rw [Ideal.subset_union_prime none none hprime]
    rintro ⟨i, hi, hle⟩
    simp only [s, Finset.mem_insert, Finset.mem_image, Set.Finite.mem_toFinset] at hi
    rcases hi with rfl | ⟨p, hp, rfl⟩
    · exact hsq hle
    · exact hassoc p hp hle
  obtain ⟨x, hx, hxU⟩ := Set.not_subset.mp hnot
  refine ⟨x, hx, fun hx2 => hxU (Set.mem_biUnion (x := none) (by simp [s]) hx2), ?_⟩
  by_contra hxreg
  have hxzero : x ∈ ⋃ p ∈ associatedPrimes R R, (p : Set R) := by
    rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors]
    exact hxreg
  obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hxzero
  exact hxU (Set.mem_biUnion (x := some p) (by simp [s, hp]) hxp)

/-- Regularity ascends from the quotient by a regular element of the
maximal ideal. -/
theorem regularLocal_of_regular_parameter_quotient
    {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {x : R}
    (hx : x ∈ maximalIdeal R) (hxreg : x ∈ R⁰)
    [Nontrivial (R ⧸ Ideal.span {x})] [IsLocalRing (R ⧸ Ideal.span {x})]
    (hq : ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (R ⧸ Ideal.span {x})) :
    ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R := by
  classical
  let I : Ideal R := Ideal.span {x}
  let Q := R ⧸ I
  let m := maximalIdeal R
  let mQ := maximalIdeal Q
  let π := Ideal.Quotient.mk I
  obtain ⟨z, hz⟩ := exists_fin_span_eq_spanFinrank mQ (IsNoetherian.noetherian _)
  choose y hy using fun j => Ideal.Quotient.mk_surjective (I := I) (z j)
  let J := Ideal.span (insert x (Set.range y))
  have hI : I ≤ J := J.span_singleton_le_iff_mem.mpr (Ideal.subset_span (by simp))
  have hIm : I ≤ m := m.span_singleton_le_iff_mem.mpr hx
  have hπx : π x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)
  have himg : π '' insert x (Set.range y) = insert 0 (Set.range z) := by
    rw [Set.image_insert_eq, hπx, ← Set.range_comp]
    congr 2
    funext j
    exact hy j
  have hmapJ : J.map π = mQ := by
    rw [show J = Ideal.span (insert x (Set.range y)) from rfl, Ideal.map_span, himg,
      Ideal.span_insert_zero, hz]
  have hmapm : m.map π = mQ := (maximalIdeal_quotient_eq_map I).symm
  have hJ : J = m := by
    have h := congrArg (Ideal.comap π) (hmapJ.trans hmapm.symm)
    rw [Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
      Ideal.comap_map_of_surjective π Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, show RingHom.ker π = I from Ideal.mk_ker, sup_eq_left.mpr hI, sup_eq_left.mpr hIm] at h
    exact h
  have hcard : (insert x (Set.range y)).encard ≤ (mQ.spanFinrank + 1 : ℕ) := by
    rw [Nat.cast_add, Nat.cast_one]
    refine (Set.encard_insert_le _ _).trans (add_le_add_left ?_ _)
    calc
      (Set.range y).encard ≤ (Set.univ : Set (Fin mQ.spanFinrank)).encard := by
        rw [← Set.image_univ]; exact Set.encard_image_le _ _
      _ = mQ.spanFinrank := by simp
  have hspan : m.spanFinrank ≤ mQ.spanFinrank + 1 := by
    rw [← hJ]
    exact_mod_cast (Submodule.spanFinrank_span_le_encard (insert x (Set.range y))).trans hcard
  have hdim : ringKrullDim Q + 1 ≤ ringKrullDim R :=
    ringKrullDim_quotient_succ_le_of_nonZeroDivisor hxreg
  rw [← hq] at hdim
  apply le_antisymm
  · have hcast : (m.spanFinrank : WithBot ℕ∞) ≤ (mQ.spanFinrank : WithBot ℕ∞) + 1 := by
      exact_mod_cast hspan
    exact hcast.trans hdim
  · rw [← maximalIdeal_height_eq_ringKrullDim]
    exact_mod_cast Ideal.height_le_spanFinrank _ (maximalIdeal.isMaximal _).ne_top

end E11Paper1
