module

public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section

namespace SerreRegularLocal

open CategoryTheory IsLocalRing

universe u

/-- A Noetherian local ring with residue field of finite projective dimension is regular.
The positive bound is stated strictly, so a projective residue field is covered at n = 0. -/
theorem regularLocal_of_residue_pd_lt (n : ℕ) (R : Type u)
    [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (h : HasProjectiveDimensionLT (ModuleCat.of R (ResidueField R)) (n + 1)) :
    ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R := by
  sorry

end SerreRegularLocal
