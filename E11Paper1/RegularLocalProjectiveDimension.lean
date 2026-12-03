module

public import E11Paper1.RegularLocalParameter
public import E11Paper1.ProjectiveDimensionExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.LocalRing.Module

@[expose] public section

namespace E11Paper1

open CategoryTheory IsLocalRing TensorProduct
open scoped TensorProduct

universe u

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

private theorem finite_free_presentation {R M : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ m : ℕ, ∃ g : (Fin m → R) →ₗ[R] M, Function.Surjective g := by
  obtain ⟨m, v, hv⟩ := Module.Finite.exists_fin (R := R) (M := M)
  refine ⟨m, Fintype.linearCombination R v, ?_⟩
  rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hv]

private abbrev moduleShortComplex {R M N P : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (h : Function.Exact f g) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
    ext a
    exact (h (f a)).mpr ⟨a, rfl⟩)

private theorem moduleShortComplex_shortExact {R M N P : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (h : Function.Exact f g) (hf : Function.Injective f) (hg : Function.Surjective g) :
    (moduleShortComplex f g h).ShortExact where
  exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mpr h
  mono_f := (ModuleCat.mono_iff_injective _).mpr hf
  epi_g := (ModuleCat.epi_iff_surjective _).mpr hg

private theorem baseChange_injective_of_regular_cokernel
    {R M N P : Type u} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    {x : R} (hx : IsSMulRegular P x) :
    Function.Injective (f.baseChange (R ⧸ Ideal.span {x})) := by
  let eM := QuotSMulTop.equivQuotTensor x M
  let eN := QuotSMulTop.equivQuotTensor x N
  have hi := quotSMulTop_map_injective_of_regular_cokernel hf hfg hx
  intro a b hab
  apply eM.symm.injective
  apply hi
  apply eN.injective
  have hn (z : QuotSMulTop x M) :
      eN (QuotSMulTop.map x f z) = f.baseChange (R ⧸ Ideal.span {x}) (eM z) :=
    LinearMap.congr_fun (QuotSMulTop.equivQuotTensor_naturality x f) z
  rw [hn, hn, eM.apply_symm_apply, eM.apply_symm_apply, hab]

private theorem split_injective_of_parameter_baseChange
    {R M N : Type u} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] [Module.Free R N]
    (f : M →ₗ[R] N) {x : R} (hx : x ∈ maximalIdeal R)
    (hs : ∃ r, r ∘ₗ f.baseChange (R ⧸ Ideal.span {x}) = LinearMap.id) :
    ∃ r, r ∘ₗ f = LinearMap.id := by
  apply (IsLocalRing.split_injective_iff_lTensor_residueField_injective f).mpr
  let I : Ideal R := Ideal.span {x}
  let Q := R ⧸ I
  let k := ResidueField R
  have hI : I ≤ RingHom.ker (residue R) := by
    rw [ker_residue]
    exact ((maximalIdeal R).span_singleton_le_iff_mem).mpr hx
  let qk : Q →+* k := Ideal.Quotient.lift I (residue R) hI
  letI : Algebra Q k := qk.toAlgebra
  haveI : IsScalarTower R Q k := IsScalarTower.of_algebraMap_eq' (by
    ext a
    exact (Ideal.Quotient.lift_mk I (residue R) hI (a := a)).symm)
  obtain ⟨r, hr⟩ := hs
  have hcomp := congrArg (fun l : Q ⊗[R] M →ₗ[Q] Q ⊗[R] M => l.baseChange k) hr
  simp only [LinearMap.baseChange_comp, LinearMap.baseChange_id] at hcomp
  have hi : Function.Injective ((f.baseChange Q).baseChange k) :=
    Function.HasLeftInverse.injective ⟨r.baseChange k, LinearMap.congr_fun hcomp⟩
  rw [LinearMap.baseChange_baseChange] at hi
  change Function.Injective (f.baseChange k)
  intro a b hab
  let e := AlgebraTensorModule.cancelBaseChange R Q k k M
  apply e.symm.injective
  apply hi
  change _ = _
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e, LinearEquiv.apply_symm_apply, hab]

/-- Quotienting by a parameter that acts injectively on both the ring and
the module preserves and reflects finite projective-dimension bounds. -/
theorem hasProjectiveDimensionLT_iff_regular_parameter_quotient
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hxR : IsSMulRegular R x) (n : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      IsSMulRegular M x →
      (HasProjectiveDimensionLT (ModuleCat.of (R ⧸ Ideal.span {x})
        ((R ⧸ Ideal.span {x}) ⊗[R] M)) (n + 1) ↔
      HasProjectiveDimensionLT (ModuleCat.of R M) (n + 1)) := by
  let Q := R ⧸ Ideal.span {x}
  induction n with
  | zero =>
      intro M _ _ _ hxM
      constructor
      swap
      · intro hR
        haveI : Projective (ModuleCat.of R M) :=
          projective_iff_hasProjectiveDimensionLT_one.mpr hR
        haveI : Module.Projective R M :=
          ModuleCat.projective_of_module_projective (ModuleCat.of R M)
        exact projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
      intro hQ
      obtain ⟨m, g, hg⟩ := finite_free_presentation (R := R) (M := M)
      let f := (LinearMap.ker g).subtype
      have hf : Function.Injective f := Subtype.val_injective
      have he : Function.Exact f g := g.exact_subtype_ker_map
      have hfe := baseChange_injective_of_regular_cokernel hf he hxM
      have hge : Function.Surjective (g.baseChange Q) := LinearMap.lTensor_surjective Q hg
      have hee : Function.Exact (f.baseChange Q) (g.baseChange Q) := lTensor_exact Q he hg
      haveI : Projective (ModuleCat.of Q (Q ⊗[R] M)) :=
        projective_iff_hasProjectiveDimensionLT_one.mpr hQ
      haveI : Module.Projective Q (Q ⊗[R] M) :=
        ModuleCat.projective_of_module_projective (ModuleCat.of Q (Q ⊗[R] M))
      obtain ⟨s, hs⟩ := Module.projective_lifting_property
        (g.baseChange Q) (LinearMap.id : Q ⊗[R] M →ₗ[Q] Q ⊗[R] M) hge
      have hsplit := ((hee.split_tfae hfe hge).out 1 2 rfl rfl).mp ⟨s, hs⟩
      have hsplit' := split_injective_of_parameter_baseChange f hx hsplit
      obtain ⟨s', hs'⟩ := ((he.split_tfae hf hg).out 2 1 rfl rfl).mp hsplit'
      haveI : Module.Projective R M := Module.Projective.of_split s' g hs'
      exact projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
  | succ n ih =>
      intro M _ _ _ hxM
      obtain ⟨m, g, hg⟩ := finite_free_presentation (R := R) (M := M)
      let K := LinearMap.ker g
      let f := K.subtype
      have hf : Function.Injective f := Subtype.val_injective
      have he : Function.Exact f g := g.exact_subtype_ker_map
      have hee : Function.Exact (f.baseChange Q) (g.baseChange Q) := lTensor_exact Q he hg
      have hS := moduleShortComplex_shortExact he hf hg
      have hSQ := moduleShortComplex_shortExact hee
        (baseChange_injective_of_regular_cokernel hf he hxM) (LinearMap.lTensor_surjective Q hg)
      have hxF : IsSMulRegular (Fin m → R) x := by
        intro a b hab
        funext i
        exact hxR (congr_fun hab i)
      letI : Module.Finite R K := inferInstance
      exact (hSQ.hasProjectiveDimensionLT_X₃_iff n inferInstance).trans
        ((ih K (hxF.submodule K x)).trans (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).symm)

end E11Paper1
