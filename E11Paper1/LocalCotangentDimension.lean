module

public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace E11Paper1

noncomputable section

open IsLocalRing

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- Generators of the actual maximal ideal bound its cotangent dimension. -/
theorem cotangent_finrank_le_of_maximal_generators {ι : Type*} [Fintype ι]
    (v : ι → maximalIdeal A)
    (hv : Ideal.span (Set.range (fun i => (v i : A))) = maximalIdeal A) :
    Module.finrank (ResidueField A) (CotangentSpace A) ≤ Fintype.card ι := by
  have hs : Submodule.span A (Set.range v) = ⊤ := by
    apply (Submodule.map_injective_of_injective
      (f := (maximalIdeal A).subtype) (Submodule.injective_subtype _))
    simpa only [Submodule.map_span, ← Set.range_comp, Function.comp_def,
      Submodule.map_top, Submodule.range_subtype, Ideal.submodule_span_eq] using congrArg (fun I : Ideal A => (I : Submodule A A)) hv
  have hc : Submodule.span (ResidueField A)
      (Set.range (fun i => (maximalIdeal A).toCotangent (v i))) = ⊤ := by
    simpa only [← Set.range_comp, Function.comp_def] using
      (CotangentSpace.span_image_eq_top_iff (s := Set.range v)).mpr hs
  exact finrank_le_of_span_eq_top hc

/-- The embedding dimension bounds Krull dimension in any Noetherian
local ring. Nakayama lifts a cotangent basis to maximal-ideal generators;
Krull's height theorem provides the bound. No regularity is assumed. -/
theorem local_krullDim_le_cotangent_finrank :
    ringKrullDim A ≤ (Module.finrank (ResidueField A) (CotangentSpace A) : WithBot ℕ∞) := by
  classical
  let n := Module.finrank (ResidueField A) (CotangentSpace A)
  let b := Module.finBasis (ResidueField A) (CotangentSpace A)
  let v : Fin n → maximalIdeal A := fun i =>
    Classical.choose ((maximalIdeal A).toCotangent_surjective (b i))
  have hv : ∀ i, (maximalIdeal A).toCotangent (v i) = b i := fun i =>
    Classical.choose_spec ((maximalIdeal A).toCotangent_surjective (b i))
  have hc : Submodule.span (ResidueField A)
      ((maximalIdeal A).toCotangent '' Set.range v) = ⊤ := by
    rw [← Set.range_comp]
    simpa only [Function.comp_def, hv] using b.span_eq
  have hs : Submodule.span A (Set.range v) = ⊤ :=
    CotangentSpace.span_image_eq_top_iff.mp hc
  have hm : Ideal.span (Set.range (fun i => (v i : A))) = maximalIdeal A := by
    have h := congrArg (Submodule.map (maximalIdeal A).subtype) hs
    apply Ideal.ext
    intro a
    rw [Submodule.map_span, ← Set.range_comp, Function.comp_def,
      Submodule.map_top, Submodule.range_subtype, Ideal.submodule_span_eq] at h
    exact (congrArg (fun I : Submodule A A => a ∈ I) h).to_iff
  let s := Finset.univ.image (fun i => (v i : A))
  have hsm : Ideal.span (s : Set A) = maximalIdeal A := by
    simpa only [s, Finset.coe_image, Finset.coe_univ, Set.image_univ] using hm
  have hp : maximalIdeal A ∈ (Ideal.span (s : Set A)).minimalPrimes := by
    rw [hsm]
    exact ⟨⟨inferInstance, le_rfl⟩, fun _ hq _ => hq.2⟩
  have hh := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp
  have hcard : s.card ≤ n := (Finset.card_image_le).trans (by simp)
  have hd : (maximalIdeal A).height ≤ (n : ℕ∞) := hh.trans (by exact_mod_cast hcard)
  rw [← maximalIdeal_height_eq_ringKrullDim]
  exact_mod_cast hd

end
end E11Paper1
