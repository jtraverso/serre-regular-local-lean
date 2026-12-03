module

public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import E11Paper1.LocalRegularityCriteria

@[expose] public section

namespace E11Paper1

noncomputable section

open IsLocalRing

universe u

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
  [IsLocalHom (algebraMap R S)] [Algebra.EssFiniteType R S]
  [Algebra.FormallyUnramified R S] [Module.Flat R S]

/-- A flat, essentially finite-type, unramified local map preserves
local Krull dimension. No regularity or domain assumption is used. -/
theorem local_krullDim_eq_of_flat_unramified : ringKrullDim S = ringKrullDim R := by
  have hc : Ideal.comap (algebraMap R S) (maximalIdeal S) = maximalIdeal R :=
    ((local_hom_TFAE (algebraMap R S)).out 0 4).mp
      (inferInstance : IsLocalHom (algebraMap R S))
  letI : (maximalIdeal S).LiesOver (maximalIdeal R) := ⟨hc.symm⟩
  have hm := Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)
  have hh := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown
    (maximalIdeal R) (maximalIdeal S)
  rw [hm, Ideal.map_quotient_self, Ideal.height_bot, add_zero] at hh
  rw [← maximalIdeal_height_eq_ringKrullDim, ← maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast hh

/-- The standard maximal-generator characterization of local regularity
ascends along a flat unramified local map. This theorem is for arbitrary
local rings, not only generic primes or codimension-one points. -/
theorem local_regular_equality_of_flat_unramified
    (hR : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R) :
    ((maximalIdeal S).spanFinrank : WithBot ℕ∞) = ringKrullDim S := by
  have hm := Algebra.FormallyUnramified.map_maximalIdeal (R := R) (S := S)
  have hgen : (maximalIdeal S).spanFinrank ≤ (maximalIdeal R).spanFinrank := by
    rw [← hm]
    exact Ideal.spanFinrank_map_le_of_fg (algebraMap R S) (IsNoetherian.noetherian _)
  have hd := local_krullDim_eq_of_flat_unramified (R := R) (S := S)
  refine le_antisymm ?_ ?_
  · calc
      ((maximalIdeal S).spanFinrank : WithBot ℕ∞) ≤
          ((maximalIdeal R).spanFinrank : WithBot ℕ∞) := by exact_mod_cast hgen
      _ = ringKrullDim R := hR
      _ = ringKrullDim S := hd.symm
  · rw [← maximalIdeal_height_eq_ringKrullDim]
    exact_mod_cast Ideal.height_le_spanFinrank (maximalIdeal S)
      (maximalIdeal.isMaximal S).ne_top

/-- Cotangent-space regularity ascends along the same arbitrary local
map. Regularity of the source remains an explicit, unproved input when
this lemma is applied to an E11 chart. -/
theorem local_cotangent_regular_equality_of_flat_unramified
    (hR : ringKrullDim R =
      (Module.finrank (ResidueField R) (CotangentSpace R) : WithBot ℕ∞)) :
    ringKrullDim S =
      (Module.finrank (ResidueField S) (CotangentSpace S) : WithBot ℕ∞) := by
  exact (local_regular_equality_iff_cotangent (A := S)).mp
    (local_regular_equality_of_flat_unramified
      ((local_regular_equality_iff_cotangent (A := R)).mpr hR))

end
end E11Paper1
