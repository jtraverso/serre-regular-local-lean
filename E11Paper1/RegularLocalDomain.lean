module

public import Mathlib
public import E11Paper1.SmoothRegularLocal
public import E11Paper1.LocalRegularityCriteria

@[expose] public section
open IsLocalRing
/-! # Regular local rings are domains (proved by induction on embedding dimension) -/

namespace E11Paper1
universe u

theorem maximalIdeal_quotient_eq_map {A : Type u} [CommRing A] [IsLocalRing A]
    (I : Ideal A) [Nontrivial (A ⧸ I)] [IsLocalRing (A ⧸ I)] :
    maximalIdeal (A ⧸ I) = (maximalIdeal A).map (Ideal.Quotient.mk I) := by
  have hI : I ≤ maximalIdeal A := le_maximalIdeal (Ideal.Quotient.nontrivial_iff.mp ‹_›)
  haveI : ((maximalIdeal A).map (Ideal.Quotient.mk I)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
  exact (IsLocalRing.eq_maximalIdeal this).symm

theorem quotient_spanFinrank_le_of_notMem_sq {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {k : ℕ} (hk : (maximalIdeal A).spanFinrank = k + 1)
    {x : A} (hx : x ∈ maximalIdeal A) (hx2 : x ∉ maximalIdeal A ^ 2)
    [Nontrivial (A ⧸ Ideal.span {x})] [IsLocalRing (A ⧸ Ideal.span {x})] :
    (maximalIdeal (A ⧸ Ideal.span {x})).spanFinrank ≤ k := by
  classical
  let κ := ResidueField A
  let V := CotangentSpace A
  let x' : maximalIdeal A := ⟨x, hx⟩
  let v : V := (maximalIdeal A).toCotangent x'
  have hv : v ≠ 0 := fun h => hx2 ((Ideal.toCotangent_eq_zero _ x').mp h)
  let W : Submodule κ V := Submodule.span κ {v}
  have hfin : Module.finrank κ V = k + 1 := by
    rw [← maximalIdeal_spanFinrank_eq_cotangent_finrank]; exact hk
  have hW : Module.finrank κ W = 1 := finrank_span_singleton hv
  have hQ : Module.finrank κ (V ⧸ W) = k := by
    have := Submodule.finrank_quotient_add_finrank W
    omega
  let b := Module.finBasisOfFinrankEq κ (V ⧸ W) hQ
  have hsurj : Function.Surjective (fun y : maximalIdeal A => W.mkQ ((maximalIdeal A).toCotangent y)) :=
    (Submodule.mkQ_surjective W).comp (maximalIdeal A).toCotangent_surjective
  let y : Fin k → maximalIdeal A := fun i => Classical.choose (hsurj (b i))
  have hy : ∀ i, W.mkQ ((maximalIdeal A).toCotangent (y i)) = b i := fun i =>
    Classical.choose_spec (hsurj (b i))
  let s : Set (maximalIdeal A) := insert x' (Set.range y)
  have hspanV : Submodule.span κ ((maximalIdeal A).toCotangent '' s) = ⊤ := by
    set N := Submodule.span κ ((maximalIdeal A).toCotangent '' s)
    have hWN : W ≤ N := by
      apply Submodule.span_le.mpr
      rintro _ rfl
      exact Submodule.subset_span ⟨x', Set.mem_insert _ _, rfl⟩
    have hmap : Submodule.map W.mkQ N = ⊤ := by
      rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [← hy i]
      exact Submodule.mem_map_of_mem
        (Submodule.subset_span ⟨y i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, rfl⟩)
    have := Submodule.comap_map_mkQ W N
    rw [hmap, Submodule.comap_top, sup_eq_right.mpr hWN] at this
    exact this.symm
  have hspanA : Submodule.span A s = ⊤ := CotangentSpace.span_image_eq_top_iff.mp hspanV
  have hm : maximalIdeal A = Ideal.span ((↑) '' s) := by
    have h := congrArg (Submodule.map (maximalIdeal A).subtype) hspanA
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h
    exact h.symm
  rw [maximalIdeal_quotient_eq_map, hm, Ideal.map_span]
  have himg : (Ideal.Quotient.mk (Ideal.span {x})) '' ((↑) '' s) =
      insert 0 (Set.range (fun i => Ideal.Quotient.mk (Ideal.span {x}) (y i : A))) := by
    simp only [s, Set.image_insert_eq, x']
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self x)]
    congr 1
    rw [← Set.range_comp, ← Set.range_comp]
    rfl
  rw [himg, Ideal.span_insert_zero]
  have h1 := Submodule.spanFinrank_span_le_encard (R := A ⧸ Ideal.span {x})
    (Set.range (fun i => Ideal.Quotient.mk (Ideal.span {x}) (y i : A)))
  have h2 : (Set.range (fun i => Ideal.Quotient.mk (Ideal.span {x}) (y i : A))).encard ≤ k := by
    calc (Set.range (fun i => Ideal.Quotient.mk (Ideal.span {x}) (y i : A))).encard
        ≤ (Set.univ : Set (Fin k)).encard := by
          rw [← Set.image_univ]; exact Set.encard_image_le _ _
      _ = k := by simp
  exact_mod_cast h1.trans h2

/-- Prime avoidance: an element of `𝔪` outside `𝔪²` and outside every minimal prime. -/
theorem exists_mem_maximalIdeal_avoid {A : Type u} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (h2 : ¬ maximalIdeal A ≤ maximalIdeal A ^ 2)
    (hmin : ∀ p ∈ minimalPrimes A, ¬ maximalIdeal A ≤ p) :
    ∃ x ∈ maximalIdeal A, x ∉ maximalIdeal A ^ 2 ∧ ∀ p ∈ minimalPrimes A, x ∉ p := by
  classical
  have hfin := minimalPrimes.finite_of_isNoetherianRing A
  let s : Finset (Option (Ideal A)) := insert none (hfin.toFinset.image some)
  let f : Option (Ideal A) → Ideal A := fun o => o.elim (maximalIdeal A ^ 2) id
  have hprime : ∀ i ∈ s, i ≠ none → i ≠ none → (f i).IsPrime := by
    intro i hi hne _
    simp only [s, Finset.mem_insert, Finset.mem_image, Set.Finite.mem_toFinset] at hi
    rcases hi with rfl | ⟨p, hp, rfl⟩
    · exact absurd rfl hne
    · exact hp.1.1
  have hnot : ¬ ((maximalIdeal A : Set A) ⊆ ⋃ i ∈ (s : Set (Option (Ideal A))), (f i : Set A)) := by
    rw [Ideal.subset_union_prime none none hprime]
    rintro ⟨i, hi, hle⟩
    simp only [s, Finset.mem_insert, Finset.mem_image, Set.Finite.mem_toFinset] at hi
    rcases hi with rfl | ⟨p, hp, rfl⟩
    · exact h2 hle
    · exact hmin p hp hle
  obtain ⟨x, hx, hxU⟩ := Set.not_subset.mp hnot
  refine ⟨x, hx, fun hx2 => hxU ?_, fun p hp hxp => hxU ?_⟩
  · exact Set.mem_biUnion (x := none) (by simp [s]) hx2
  · exact Set.mem_biUnion (x := some p) (by simp [s, hp]) hxp

theorem isDomain_of_regular_aux (n : ℕ) : ∀ (A : Type u) [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A], (maximalIdeal A).spanFinrank = n →
      ((n : ℕ) : WithBot ℕ∞) = ringKrullDim A → IsDomain A := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A _ _ _ hspan hdim
  rcases n with _ | k
  · have hbot : maximalIdeal A = ⊥ :=
      (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).mp hspan
    exact (isField_iff_maximalIdeal_eq.mpr hbot).isDomain
  · have h2 : ¬ maximalIdeal A ≤ maximalIdeal A ^ 2 := by
      intro hle
      have hbot : maximalIdeal A = ⊥ := by
        apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) _
          (IsNoetherian.noetherian _)
        · rw [Ideal.smul_eq_mul, ← pow_two]; exact hle
        · rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      rw [hbot, Submodule.spanFinrank_bot] at hspan
      omega
    have hmin : ∀ p ∈ minimalPrimes A, ¬ maximalIdeal A ≤ p := by
      intro p hp hle
      have hpm : p = maximalIdeal A := le_antisymm (le_maximalIdeal hp.1.1.ne_top) hle
      subst hpm
      have h0 := Ideal.primeHeight_eq_zero_iff.mpr hp
      have h1 := maximalIdeal_primeHeight_eq_ringKrullDim (R := A)
      rw [h0, ← hdim] at h1
      norm_cast at h1
    obtain ⟨x, hx, hx2, hxmin⟩ := exists_mem_maximalIdeal_avoid h2 hmin
    have hne : Ideal.span {x} ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top]
      exact (mem_maximalIdeal x).mp hx
    haveI : Nontrivial (A ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hne
    haveI : IsLocalRing (A ⧸ Ideal.span {x}) :=
      .of_surjective' _ Ideal.Quotient.mk_surjective
    have hs' := quotient_spanFinrank_le_of_notMem_sq hspan hx hx2
    have hd1 : ringKrullDim A ≤ ringKrullDim (A ⧸ Ideal.span {x}) + 1 := by
      have := ringKrullDim_le_ringKrullDim_quotient_add_card ({x} : Finset A) (by
        intro y hy
        simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hy
        subst hy
        rw [← Ideal.jacobson_bot, jacobson_eq_maximalIdeal ⊥ bot_ne_top]
        exact hx)
      rw [Finset.coe_singleton, Finset.card_singleton] at this
      exact_mod_cast this
    have hd2 : ringKrullDim (A ⧸ Ideal.span {x}) ≤
        (maximalIdeal (A ⧸ Ideal.span {x})).spanFinrank := by
      rw [← maximalIdeal_height_eq_ringKrullDim]
      exact_mod_cast Ideal.height_le_spanFinrank _ (maximalIdeal.isMaximal _).ne_top
    have heq : (maximalIdeal (A ⧸ Ideal.span {x})).spanFinrank = k ∧
        (((maximalIdeal (A ⧸ Ideal.span {x})).spanFinrank : ℕ) : WithBot ℕ∞) =
          ringKrullDim (A ⧸ Ideal.span {x}) := by
      obtain ⟨e, he⟩ : ∃ e : ℕ, ringKrullDim (A ⧸ Ideal.span {x}) = e := by
        have h0 := ringKrullDim_nonneg_of_nontrivial (R := A ⧸ Ideal.span {x})
        generalize ringKrullDim (A ⧸ Ideal.span {x}) = d at hd2 h0
        induction d using WithBot.recBotCoe with
        | bot => exact absurd h0 (by simp)
        | coe e =>
          induction e using ENat.recTopCoe with
          | top =>
            exfalso
            have h3 : (⊤ : ℕ∞) ≤
                ((maximalIdeal (A ⧸ Ideal.span {x})).spanFinrank : ℕ∞) := by
              exact_mod_cast hd2
            exact ENat.coe_ne_top _ (top_le_iff.mp h3)
          | coe m => exact ⟨m, rfl⟩
      rw [he] at hd1 hd2 ⊢
      rw [← hdim] at hd1
      norm_cast at hd1 hd2 ⊢
      omega
    have hdom := ih _ (by omega) (A ⧸ Ideal.span {x}) rfl heq.2
    have hprime : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp hdom
    obtain ⟨p, hp, hple⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ Ideal.span {x})
    have hpsmul : p ≤ maximalIdeal A • p := by
      intro y hy
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hple hy)
      have ha : a ∈ p := (hp.1.1.mem_or_mem hy).resolve_right (hxmin p hp)
      rw [mul_comm]
      exact Submodule.smul_mem_smul hx ha
    have hpbot : p = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) p
      (IsNoetherian.noetherian _) hpsmul (by rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top])
    have hbot : (⊥ : Ideal A).IsPrime := hpbot ▸ hp.1.1
    exact IsDomain.of_bot_isPrime A

/-- **A regular local ring is a domain.** Regularity is the numerical
condition `μ(𝔪) = dim`; no domain hypothesis is assumed. -/
theorem isDomain_of_regular_local {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (h : ((maximalIdeal A).spanFinrank : WithBot ℕ∞) = ringKrullDim A) : IsDomain A :=
  isDomain_of_regular_aux _ A rfl h

/-- Every local ring of a smooth algebra over a field is a domain. -/
theorem smooth_localization_isDomain (K A : Type u) [Field K] [CommRing A] [Algebra K A]
    [Algebra.Smooth K A] (p : Ideal A) [p.IsPrime] : IsDomain (Localization.AtPrime p) := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  exact isDomain_of_regular_local (smooth_localization_regular K A p)

end E11Paper1
