module

public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Mathlib.Algebra.Category.ModuleCat.Projective

@[expose] public section

/-!
# Projective dimension under an exact functor

This is the categorical induction needed for the polynomial-extension route.
It is stated independently of modules: an exact additive functor preserving
projective objects preserves every finite projective-dimension bound.
-/

universe w v u v' u'

namespace E11Paper1

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughProjectives C]
variable {D : Type u'} [Category.{v'} D] [Abelian D]

/-- An exact additive functor preserving projective objects preserves finite
projective-dimension bounds. -/
theorem hasProjectiveDimensionLT_obj_of_exact
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F.PreservesProjectiveObjects]
    (X : C) (n : ℕ) [HasProjectiveDimensionLT X n] :
    HasProjectiveDimensionLT (F.obj X) n := by
  induction n using Nat.twoStepInduction generalizing X with
  | zero =>
      exact (F.map_isZero (isZero_of_hasProjectiveDimensionLT_zero X))
        |>.hasProjectiveDimensionLT_zero
  | one =>
      haveI : Projective X :=
        projective_iff_hasProjectiveDimensionLT_one.2 inferInstance
      haveI : Projective (F.obj X) := F.projective_obj X
      infer_instance
  | more n _ ih =>
      let P : ProjectivePresentation X :=
        Classical.choice (EnoughProjectives.presentation X)
      let S := ShortComplex.mk (kernel.ι P.f) P.f (kernel.condition P.f)
      have hS : S.ShortExact :=
        { exact := ShortComplex.exact_kernel P.f
          mono_f := inferInstance
          epi_g := P.epi }
      have hK : HasProjectiveDimensionLT S.X₁ (n + 1) :=
        (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).1 inferInstance
      letI := hK
      have hKF : HasProjectiveDimensionLT (F.obj S.X₁) (n + 1) := ih S.X₁
      have hSF : (S.map F).ShortExact := hS.map_of_exact F
      have hPF : HasProjectiveDimensionLT (F.obj S.X₂) (n + 2) := by
        haveI : Projective (F.obj S.X₂) := F.projective_obj S.X₂
        haveI : HasProjectiveDimensionLT (F.obj S.X₂) 1 := inferInstance
        exact hasProjectiveDimensionLT_of_ge _ 1 (n + 2) (by omega)
      exact hSF.hasProjectiveDimensionLT_X₃ (n + 1) hKF hPF

end E11Paper1

namespace E11Paper1

open CategoryTheory CategoryTheory.Limits

universe u₁

/-- Flat extension of scalars preserves every finite projective-dimension
bound. -/
theorem ModuleCat.extendScalars_hasProjectiveDimensionLT
    {R S : Type u₁} [CommRing R] [CommRing S]
    [Small.{u₁} R] [Small.{u₁} S]
    (f : R →+* S) (hf : f.Flat) (M : ModuleCat.{u₁} R) (n : ℕ)
    [CategoryTheory.HasProjectiveDimensionLT M n] :
    CategoryTheory.HasProjectiveDimensionLT ((ModuleCat.extendScalars f).obj M) n := by
  letI : PreservesFiniteLimits (ModuleCat.extendScalars f) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  letI : (ModuleCat.extendScalars f).Additive :=
    CategoryTheory.Functor.additive_of_preserves_binary_products _
  letI : (ModuleCat.extendScalars f).PreservesProjectiveObjects :=
    CategoryTheory.Functor.preservesProjectiveObjects_of_adjunction_of_preservesEpimorphisms
      (ModuleCat.extendRestrictScalarsAdj f)
  exact hasProjectiveDimensionLT_obj_of_exact (ModuleCat.extendScalars f) M n

end E11Paper1
