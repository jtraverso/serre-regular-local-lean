module

public import E11Paper1.EtaleLocalRegularity
public import E11Paper1.PolynomialPrimeGeneration

@[expose] public section

/-!
# Smooth algebras over a field have regular local rings at EVERY prime

The numerical regular-local condition used throughout is
`μ(𝔪) = dim`, where `μ(𝔪) = (maximalIdeal _).spanFinrank`; by
`local_regular_equality_iff_cotangent` it is equivalent to
`dim = dim_κ 𝔪/𝔪²`.
-/

namespace E11Paper1

noncomputable section

open IsLocalRing

universe u

/-- The numerical regular-local condition is invariant under ring isomorphism. -/
theorem local_regular_equality_of_ringEquiv {L L' : Type u} [CommRing L] [CommRing L']
    [IsLocalRing L] [IsLocalRing L'] [IsNoetherianRing L] [IsNoetherianRing L']
    (e : L ≃+* L')
    (h : ((maximalIdeal L).spanFinrank : WithBot ℕ∞) = ringKrullDim L) :
    ((maximalIdeal L').spanFinrank : WithBot ℕ∞) = ringKrullDim L' := by
  have hmap : (maximalIdeal L).map (e : L →+* L') = maximalIdeal L' := by
    apply le_antisymm
    · rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      exact (mem_maximalIdeal x).mp hx ((isUnit_map_iff (e : L →+* L') x).mp hu)
    · intro y hy
      have hy' : e.symm y ∈ maximalIdeal L := by
        rw [mem_maximalIdeal, mem_nonunits_iff]
        intro hu
        exact (mem_maximalIdeal y).mp hy (by simpa using hu.map (e : L →+* L'))
      simpa using Ideal.mem_map_of_mem (e : L →+* L') hy'
  have hle : (maximalIdeal L').spanFinrank ≤ (maximalIdeal L).spanFinrank := by
    rw [← hmap]
    exact Ideal.spanFinrank_map_le_of_fg _ (IsNoetherian.noetherian _)
  have hdim : ringKrullDim L = ringKrullDim L' := ringKrullDim_eq_of_ringEquiv e
  refine le_antisymm ?_ ?_
  · calc ((maximalIdeal L').spanFinrank : WithBot ℕ∞) ≤ (maximalIdeal L).spanFinrank := by
          exact_mod_cast hle
      _ = ringKrullDim L' := h.trans hdim
  · rw [← maximalIdeal_height_eq_ringKrullDim]
    exact_mod_cast Ideal.height_le_spanFinrank (maximalIdeal L')
      (maximalIdeal.isMaximal L').ne_top

/-- Etale ascent at an arbitrary prime: if the local ring of the base at the
contracted prime satisfies the regular-local equality, so does the local ring
of the etale algebra. -/
theorem etale_atPrime_regular {P S : Type u} [CommRing P] [CommRing S] [Algebra P S]
    [IsNoetherianRing P] [Algebra.Etale P S] (q : Ideal S) [q.IsPrime]
    (hP : ((maximalIdeal (Localization.AtPrime (q.comap (algebraMap P S)))).spanFinrank :
        WithBot ℕ∞) = ringKrullDim (Localization.AtPrime (q.comap (algebraMap P S)))) :
    ((maximalIdeal (Localization.AtPrime q)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime q) := by
  set Q := q.comap (algebraMap P S) with hQ
  haveI : q.LiesOver Q := ⟨rfl⟩
  haveI : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing P S
  haveI : Algebra.FormallyUnramified P (Localization.AtPrime q) :=
    Algebra.FormallyUnramified.comp P S _
  haveI : Algebra.FormallyUnramified (Localization.AtPrime Q) (Localization.AtPrime q) :=
    inferInstance
  haveI : Algebra.EssFiniteType P (Localization.AtPrime q) :=
    Algebra.EssFiniteType.comp P S _
  haveI : Algebra.EssFiniteType (Localization.AtPrime Q) (Localization.AtPrime q) :=
    Algebra.EssFiniteType.of_comp P _ _
  haveI : Module.Flat (Localization.AtPrime Q) (Localization.AtPrime q) :=
    RingHom.Flat.localRingHom (f := algebraMap P S)
      (RingHom.flat_algebraMap_iff.mpr inferInstance) q Q rfl
  haveI : IsLocalHom (algebraMap (Localization.AtPrime Q) (Localization.AtPrime q)) :=
    Localization.isLocalHom_localRingHom _ _ _ rfl
  exact local_regular_equality_of_flat_unramified hP

/-- **Smooth over a field implies regular at every prime.** -/
theorem smooth_localization_regular (K A : Type u) [Field K] [CommRing A] [Algebra K A]
    [Algebra.Smooth K A] (p : Ideal A) [p.IsPrime] :
    ((maximalIdeal (Localization.AtPrime p)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime p) := by
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  haveI : Algebra.IsSmoothAt K p := Algebra.FormallySmooth.comp K A _
  obtain ⟨f, hf, n, alg, tower, hstd⟩ :=
    Algebra.IsSmoothAt.exists_isStandardEtale_mvPolynomial (R := K) (p := p)
  letI := alg
  haveI : Algebra.Etale (MvPolynomial (Fin n) K) (Localization.Away f) := inferInstance
  obtain ⟨p', hp', hcomap⟩ : ∃ p' : Ideal (Localization.Away f), p'.IsPrime ∧
      p'.comap (algebraMap A (Localization.Away f)) = p := by
    have hdisj : Disjoint (Submonoid.powers f : Set A) p :=
      (Ideal.disjoint_powers_iff_notMem _ (Ideal.IsPrime.isRadical ‹_›)).mpr hf
    exact ⟨_, IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers f) _ p ‹_› hdisj,
      IsLocalization.comap_map_of_isPrime_disjoint (Submonoid.powers f) _ ‹_› hdisj⟩
  subst hcomap
  have hpoly := localization_regular_of_primesLocallyGeneratedByHeight
    (primesLocallyGeneratedByHeight_mvPolynomial K n)
    (p'.comap (algebraMap (MvPolynomial (Fin n) K) (Localization.Away f)))
  have hreg := etale_atPrime_regular p' hpoly
  exact local_regular_equality_of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization
      (Submonoid.powers f) p').toRingEquiv.symm hreg

theorem smooth_localization_regular_cotangent (K A : Type u) [Field K] [CommRing A]
    [Algebra K A] [Algebra.Smooth K A] (p : Ideal A) [p.IsPrime] :
    ringKrullDim (Localization.AtPrime p) =
      (Module.finrank (ResidueField (Localization.AtPrime p))
        (CotangentSpace (Localization.AtPrime p)) : WithBot ℕ∞) := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  exact (local_regular_equality_iff_cotangent (A := Localization.AtPrime p)).mp
    (smooth_localization_regular K A p)

end
end E11Paper1
