module

public import E11Paper1.RegularLocalProjectiveDimension
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.KrullDimension.Field

@[expose] public section

namespace E11Paper1

open CategoryTheory IsLocalRing TensorProduct
open scoped Pointwise TensorProduct

universe u

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

private theorem residueShortExact {R : Type u} [CommRing R] [IsLocalRing R] :
    ∃ S : ShortComplex (ModuleCat.{u} R),
      S.X₁ = ModuleCat.of R (maximalIdeal R) ∧ S.X₂ = ModuleCat.of R R ∧
      S.X₃ = ModuleCat.of R (ResidueField R) ∧ S.ShortExact := by
  let f := (maximalIdeal R).subtype
  let g := Algebra.linearMap R (ResidueField R)
  have he : Function.Exact f g := fun a => by
    change residue R a = 0 ↔ a ∈ Set.range f
    rw [residue_eq_zero_iff]
    exact ⟨fun h => ⟨⟨a, h⟩, rfl⟩, fun ⟨v, hv⟩ => hv ▸ v.2⟩
  let S := ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
    ext a
    exact (he (f a)).mpr ⟨a, rfl⟩)
  exact ⟨S, rfl, rfl, rfl, {
    exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr he
    mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
    epi_g := (ModuleCat.epi_iff_surjective _).mpr residue_surjective }⟩

/-- If the residue field is projective over a local ring, then the local
ring itself is a field. -/
theorem isField_of_residue_hasProjectiveDimensionLT_one {R : Type u}
    [CommRing R] [IsLocalRing R]
    (h : HasProjectiveDimensionLT (ModuleCat.of R (ResidueField R)) 1) :
    IsField R := by
  haveI : Projective (ModuleCat.of R (ResidueField R)) :=
    projective_iff_hasProjectiveDimensionLT_one.mpr h
  haveI : Module.Projective R (ResidueField R) :=
    ModuleCat.projective_of_module_projective (ModuleCat.of R (ResidueField R))
  let g := Algebra.linearMap R (ResidueField R)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g
    (LinearMap.id : ResidueField R →ₗ[R] ResidueField R) residue_surjective
  have h1 : residue R (s 1) = 1 := LinearMap.congr_fun hs 1
  have hu : IsUnit (s 1) := (residue_ne_zero_iff_isUnit _).mp (by rw [h1]; exact one_ne_zero)
  apply isField_iff_maximalIdeal_eq.mpr
  apply le_antisymm ?_ bot_le
  intro a ha
  have ha0 : residue R a = 0 := (residue_eq_zero_iff _).mpr ha
  have hmul : a * s 1 = 0 := by
    change a • s (1 : ResidueField R) = 0
    rw [← map_smul]
    change s (residue R a * 1) = 0
    rw [ha0, zero_mul, map_zero]
  exact Ideal.mem_bot.mpr (hu.mul_left_eq_zero.mp hmul)

/-- For a minimal parameter x, the residue field splits off the extension
of scalars of the maximal ideal to R/(x). -/
private theorem residue_retract_of_minimal_parameter
    {R : Type u} [CommRing R] [IsLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2)
    [Nontrivial (R ⧸ Ideal.span {x})] [IsLocalRing (R ⧸ Ideal.span {x})] :
    Nonempty (Retract (ModuleCat.of (R ⧸ Ideal.span {x})
      (ResidueField (R ⧸ Ideal.span {x})))
      (ModuleCat.of (R ⧸ Ideal.span {x}) ((R ⧸ Ideal.span {x}) ⊗[R] (maximalIdeal R)))) := by
  let Q := R ⧸ Ideal.span {x}
  let m := maximalIdeal R
  let k := ResidueField R
  let kQ := ResidueField Q
  let π : R →+* Q := Ideal.Quotient.mk _
  letI : IsLocalHom π := IsLocalHom.of_surjective π Ideal.Quotient.mk_surjective
  letI : Algebra R kQ := ((residue Q).comp π).toAlgebra
  letI : IsScalarTower R Q kQ := IsScalarTower.of_algebraMap_eq' rfl
  let kr := ResidueField.map π
  let krLin : k →ₗ[R] kQ :=
    { toFun := kr
      map_add' := kr.map_add
      map_smul' := fun r a => by
        change kr (residue R r * a) = residue Q (π r) * kr a
        rw [map_mul, ResidueField.map_residue] }
  have hkrs : Function.Surjective kr := by
    intro b
    obtain ⟨q, rfl⟩ := residue_surjective (R := Q) b
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective (I := Ideal.span {x}) q
    exact ⟨residue R r, rfl⟩
  let ek : k ≃ₗ[R] kQ := LinearEquiv.ofBijective krLin ⟨kr.injective, hkrs⟩
  let x' : m := ⟨x, hx⟩
  let W := x • (⊤ : Submodule R m)
  let C := QuotSMulTop x m
  let qx : C := W.mkQ x'
  let i₀ := LinearMap.toSpanSingleton R C qx
  have hi₀ : m ≤ LinearMap.ker i₀ := by
    intro r hr
    change r • W.mkQ x' = 0
    rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨⟨r, hr⟩, Submodule.mem_top, ?_⟩
    apply Subtype.ext
    exact mul_comm x r
  let i : k →ₗ[R] C := m.liftQ i₀ hi₀
  have hv : m.toCotangent x' ≠ 0 := fun h => hx2 ((Ideal.toCotangent_eq_zero _ x').mp h)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one k hv
  let p₀ : m →ₗ[R] k := (ℓ.restrictScalars R).comp m.toCotangent
  have hp₀ : W ≤ LinearMap.ker p₀ := by
    intro a ha
    obtain ⟨y, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp ha
    change p₀ (x • y) = 0
    rw [map_smul]
    change residue R x * p₀ y = 0
    rw [(residue_eq_zero_iff _).mpr hx, zero_mul]
  let p : C →ₗ[R] k := W.liftQ p₀ hp₀
  have hsplit (a : k) : p (i a) = a := by
    obtain ⟨r, rfl⟩ := residue_surjective (R := R) a
    change p (r • qx) = residue R r
    rw [map_smul]
    have hpx : p qx = 1 := hℓ
    rw [hpx]
    change residue R r * (1 : k) = residue R r
    exact mul_one _
  let e := QuotSMulTop.equivQuotTensor x m
  let ins : kQ →ₗ[R] Q ⊗[R] m := e.toLinearMap ∘ₗ i ∘ₗ ek.symm.toLinearMap
  let proj : Q ⊗[R] m →ₗ[R] kQ := ek.toLinearMap ∘ₗ p ∘ₗ e.symm.toLinearMap
  have hsurj : Function.Surjective (algebraMap R Q) := Ideal.Quotient.mk_surjective
  let insQ := ins.extendScalarsOfSurjective hsurj
  let projQ := proj.extendScalarsOfSurjective hsurj
  refine ⟨⟨ModuleCat.ofHom insQ, ModuleCat.ofHom projQ, ?_⟩⟩
  ext a
  change ek (p (e.symm (e (i (ek.symm a))))) = a
  rw [e.symm_apply_apply, hsplit, ek.apply_symm_apply]

/-- A regular parameter outside the square of the maximal ideal lowers
the projective-dimension bound on the residue field by one. -/
theorem residue_hasProjectiveDimensionLT_parameter_quotient
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2)
    (hxR : IsSMulRegular R x) (n : ℕ)
    (h : HasProjectiveDimensionLT (ModuleCat.of R (ResidueField R)) (n + 2))
    [Nontrivial (R ⧸ Ideal.span {x})] [IsLocalRing (R ⧸ Ideal.span {x})] :
    HasProjectiveDimensionLT (ModuleCat.of (R ⧸ Ideal.span {x})
      (ResidueField (R ⧸ Ideal.span {x}))) (n + 1) := by
  let m := maximalIdeal R
  let Q := R ⧸ Ideal.span {x}
  have hm : HasProjectiveDimensionLT (ModuleCat.of R m) (n + 1) := by
    obtain ⟨S, h₁, h₂, h₃, hS⟩ := residueShortExact (R := R)
    have hproj : Projective S.X₂ := h₂.symm ▸ inferInstanceAs (Projective (ModuleCat.of R R))
    have hpd := (hS.hasProjectiveDimensionLT_X₃_iff n hproj).mp (h₃.symm ▸ h)
    exact h₁ ▸ hpd
  haveI : HasProjectiveDimensionLT (ModuleCat.of Q (Q ⊗[R] m)) (n + 1) :=
    (hasProjectiveDimensionLT_iff_regular_parameter_quotient hx hxR n m
      (hxR.submodule m x)).mpr hm
  obtain ⟨r⟩ := residue_retract_of_minimal_parameter hx hx2
  exact r.hasProjectiveDimensionLT (n + 1)

end E11Paper1
