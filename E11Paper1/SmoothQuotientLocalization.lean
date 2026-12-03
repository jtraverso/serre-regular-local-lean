module

public import E11Paper1.RegularLocalDomain

@[expose] public section

/-!
# Localized quotients by smooth closed subschemes

If `D ⧸ I` is smooth over a field, then for every prime `p ⊇ I` the localized
quotient `D_p ⧸ I D_p` (the local ring of the closed subscheme `V(I)` at `p`,
computed inside the ambient local ring) is regular and a domain.
-/

namespace E11Paper1

noncomputable section

open IsLocalRing

universe u

/-- `D_p ⧸ I D_p` is the localization of `D ⧸ I` at the image of `p`. -/
def quotientLocalizationEquiv {D : Type u} [CommRing D] (I : Ideal D) (p : Ideal D) [p.IsPrime]
    (hp : I ≤ p) [(p.map (Ideal.Quotient.mk I)).IsPrime] :
    Localization.AtPrime (p.map (Ideal.Quotient.mk I)) ≃+*
      (Localization.AtPrime p ⧸ I.map (algebraMap D (Localization.AtPrime p))) := by
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ p := by rwa [Ideal.mk_ker]
  let pbar : Ideal (D ⧸ I) := p.map (Ideal.Quotient.mk I)
  let Ip := I.map (algebraMap D (Localization.AtPrime p))
  have H : (Ideal.Quotient.mk Ip).comp (algebraMap D (Localization.AtPrime p)) =
      (algebraMap (D ⧸ I) (Localization.AtPrime p ⧸ Ip)).comp (Ideal.Quotient.mk I) := by
    ext x; rfl
  have hloc : IsLocalization (p.primeCompl.map (Ideal.Quotient.mk I))
      (Localization.AtPrime p ⧸ Ip) :=
    IsLocalization.of_surjective (M := p.primeCompl) (S := Localization.AtPrime p)
      (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective (Ideal.Quotient.mk Ip)
      Ideal.Quotient.mk_surjective H (by rw [Ideal.mk_ker, Ideal.mk_ker])
  have hM : p.primeCompl.map (Ideal.Quotient.mk I) = pbar.primeCompl := by
    ext y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hmem : ∀ z, Ideal.Quotient.mk I z ∈ pbar ↔ z ∈ p := fun z => by
      rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective,
        sup_eq_left.mpr hker]
    simp only [Submonoid.mem_map, Ideal.primeCompl, Submonoid.mem_mk, Subsemigroup.mem_mk,
      Set.mem_compl_iff, SetLike.mem_coe]
    constructor
    · rintro ⟨a, ha, hax⟩
      rw [← hax, hmem]; exact ha
    · intro h
      exact ⟨x, fun hx => h ((hmem x).mpr hx), rfl⟩
  rw [hM] at hloc
  exact (IsLocalization.algEquiv pbar.primeCompl (Localization.AtPrime pbar)
    (Localization.AtPrime p ⧸ Ip)).toRingEquiv

theorem map_quotient_isPrime {D : Type u} [CommRing D] (I : Ideal D) (p : Ideal D) [p.IsPrime]
    (hp : I ≤ p) : (p.map (Ideal.Quotient.mk I)).IsPrime :=
  Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])

/-- The local ring of a smooth closed subscheme, computed in the ambient local
ring, is a domain. -/
theorem localization_quotient_isDomain_of_smooth {K D : Type u} [Field K] [CommRing D]
    (g : K →+* D) (I : Ideal D) (hsm : ((Ideal.Quotient.mk I).comp g).Smooth)
    (p : Ideal D) [p.IsPrime] (hp : I ≤ p) :
    IsDomain (Localization.AtPrime p ⧸ I.map (algebraMap D (Localization.AtPrime p))) := by
  letI := ((Ideal.Quotient.mk I).comp g).toAlgebra
  haveI : Algebra.Smooth K (D ⧸ I) := hsm
  haveI := map_quotient_isPrime I p hp
  haveI := smooth_localization_isDomain K (D ⧸ I) (p.map (Ideal.Quotient.mk I))
  exact (quotientLocalizationEquiv I p hp).symm.injective.isDomain _

/-- The local ring of a smooth closed subscheme, computed in the ambient local
ring, satisfies the regular-local equality `μ(𝔪) = dim`. -/
theorem localization_quotient_regular_of_smooth {K D : Type u} [Field K] [CommRing D]
    (g : K →+* D) (I : Ideal D) (hsm : ((Ideal.Quotient.mk I).comp g).Smooth)
    (p : Ideal D) [p.IsPrime] (hp : I ≤ p)
    [IsLocalRing (Localization.AtPrime p ⧸ I.map (algebraMap D (Localization.AtPrime p)))] :
    ((maximalIdeal (Localization.AtPrime p ⧸
        I.map (algebraMap D (Localization.AtPrime p)))).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (Localization.AtPrime p ⧸ I.map (algebraMap D (Localization.AtPrime p))) := by
  letI := ((Ideal.Quotient.mk I).comp g).toAlgebra
  haveI : Algebra.Smooth K (D ⧸ I) := hsm
  haveI := map_quotient_isPrime I p hp
  haveI : IsNoetherianRing (D ⧸ I) := Algebra.FiniteType.isNoetherianRing K (D ⧸ I)
  haveI : IsNoetherianRing (Localization.AtPrime p ⧸
      I.map (algebraMap D (Localization.AtPrime p))) :=
    isNoetherianRing_of_ringEquiv _ (quotientLocalizationEquiv I p hp)
  exact local_regular_equality_of_ringEquiv (quotientLocalizationEquiv I p hp)
    (smooth_localization_regular K (D ⧸ I) (p.map (Ideal.Quotient.mk I)))

end
end E11Paper1
