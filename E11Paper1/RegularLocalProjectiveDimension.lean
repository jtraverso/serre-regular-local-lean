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
      have hsplit := ((hee.split_tfae hfe hge).out 0 1 rfl rfl).mp ⟨s, hs⟩
      have hsplit' := split_injective_of_parameter_baseChange f hx hsplit
      obtain ⟨s', hs'⟩ := ((he.split_tfae hf hg).out 1 0 rfl rfl).mp hsplit'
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
/-- Every finite module over a Noetherian regular local ring of dimension d
has projective dimension at most d. -/
theorem regularLocal_finiteModule_hasProjectiveDimensionLT (d : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
      (maximalIdeal R).spanFinrank = d → ringKrullDim R = (d : WithBot ℕ∞) →
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
        HasProjectiveDimensionLT (ModuleCat.of R M) (d + 1) := by
  induction d with
  | zero =>
      intro R _ _ _ hspan _ M _ _ _
      have hbot : maximalIdeal R = ⊥ :=
        (Submodule.spanFinrank_eq_zero_iff_eq_bot (IsNoetherian.noetherian _)).mp hspan
      letI : Field R := (isField_iff_maximalIdeal_eq.mpr hbot).toField
      exact projective_iff_hasProjectiveDimensionLT_one.mp inferInstance
  | succ d ih =>
      intro R _ _ _ hspan hdim M _ _ _
      have hsq : ¬ maximalIdeal R ≤ maximalIdeal R ^ 2 := by
        intro hle
        have hbot : maximalIdeal R = ⊥ := by
          apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) _
            (IsNoetherian.noetherian _)
          · rw [Ideal.smul_eq_mul, ← pow_two]; exact hle
          · rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]
        rw [hbot, Submodule.spanFinrank_bot] at hspan
        omega
      obtain ⟨x, hx, hx2⟩ := Set.not_subset.mp hsq
      let Q := R ⧸ Ideal.span {x}
      letI : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr
        (by rw [Ne, Ideal.span_singleton_eq_top]; exact (mem_maximalIdeal x).mp hx)
      letI : IsLocalRing Q := .of_surjective' _ Ideal.Quotient.mk_surjective
      obtain ⟨hxR, hspanQ, hdimQ⟩ := regularLocal_parameter_quotient hspan hdim hx hx2
      obtain ⟨m, g, hg⟩ := finite_free_presentation (R := R) (M := M)
      let K := LinearMap.ker g
      have hxF : IsSMulRegular (Fin m → R) x := by
        intro a b hab
        funext i
        exact hxR (congr_fun hab i)
      letI : Module.Finite R K := inferInstance
      have hKQ := ih Q hspanQ hdimQ (Q ⊗[R] K)
      have hK := (hasProjectiveDimensionLT_iff_regular_parameter_quotient hx hxR d K
        (hxF.submodule K x)).mp hKQ
      have hS := moduleShortComplex_shortExact g.exact_subtype_ker_map Subtype.val_injective hg
      exact (hS.hasProjectiveDimensionLT_X₃_iff d inferInstance).mpr hK


/-- The residue field at every prime of a Noetherian regular local ring
has finite projective dimension over the localization at that prime. -/
theorem regularLocal_localizedResidue_hasProjectiveDimensionLT
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {d : ℕ}
    (hspan : (maximalIdeal R).spanFinrank = d) (hdim : ringKrullDim R = (d : WithBot ℕ∞))
    (p : Ideal R) [p.IsPrime] :
    HasProjectiveDimensionLT (ModuleCat.of (Localization.AtPrime p)
      (ResidueField (Localization.AtPrime p))) (d + 1) := by
  let L := Localization.AtPrime p
  letI := regularLocal_finiteModule_hasProjectiveDimensionLT d R hspan hdim (R ⧸ p)
  have hf : (algebraMap R L).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat L p.primeCompl)
  have hpd := ModuleCat.extendScalars_hasProjectiveDimensionLT (algebraMap R L)
    hf (ModuleCat.of R (R ⧸ p)) (d + 1)
  let U := (ModuleCat.restrictScalars (algebraMap R L)).obj (ModuleCat.of L L)
  letI : IsScalarTower R L U := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let u : U ≃ₗ[L] L := LinearEquiv.refl L L
  let w : ((ModuleCat.extendScalars (algebraMap R L)).obj (ModuleCat.of R (R ⧸ p)))
      ≃ₗ[L] L ⊗[R] (R ⧸ p) :=
    AlgebraTensorModule.congr u (LinearEquiv.refl R (R ⧸ p))
  letI := hpd
  haveI : HasProjectiveDimensionLT (ModuleCat.of L (L ⊗[R] (R ⧸ p))) (d + 1) :=
    hasProjectiveDimensionLT_of_iso w.toModuleIso (d + 1)
  let e := p.qoutMapEquivTensorQout L
  have hp : p.map (algebraMap R L) = maximalIdeal L :=
    IsLocalization.AtPrime.map_eq_maximalIdeal p L
  let e' : (ResidueField L) ≃ₗ[L] L ⊗[R] (R ⧸ p) :=
    (Submodule.quotEquivOfEq _ _ hp.symm).trans e
  exact hasProjectiveDimensionLT_of_iso e'.symm.toModuleIso (d + 1)
end E11Paper1
