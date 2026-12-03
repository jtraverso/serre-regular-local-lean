module

public import E11Paper1.LocalCotangentDimension

@[expose] public section

namespace E11Paper1

noncomputable section

open IsLocalRing

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

/-- Nakayama identifies the minimum number of maximal-ideal generators
with the dimension of the actual residue-field cotangent space. -/
theorem maximalIdeal_spanFinrank_eq_cotangent_finrank :
    (maximalIdeal A).spanFinrank =
      Module.finrank (ResidueField A) (CotangentSpace A) := by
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
    simpa only [Submodule.map_span, ← Set.range_comp, Function.comp_def,
      Submodule.map_top, Submodule.range_subtype] using h
  have hupper : (maximalIdeal A).spanFinrank ≤ (n : ℕ∞) := by
    rw [← hm]
    exact (Submodule.spanFinrank_span_le_encard _).trans
      (by simpa using Set.encard_image_le (fun i : Fin n => (v i : A)) Set.univ)
  obtain ⟨s, hcard, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal A)).exists_span_set_encard_eq_spanFinrank
  have hfinite : s.Finite := Set.finite_of_encard_le_coe (hcard.trans_le hupper)
  letI : Fintype s := hfinite.fintype
  let w : s → maximalIdeal A := fun x =>
    ⟨x.1, hspan ▸ Submodule.subset_span x.2⟩
  have hw : Ideal.span (Set.range (fun x => (w x : A))) = maximalIdeal A := by
    have hr : Set.range (fun x => (w x : A)) = s := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.2
      · intro hx
        exact ⟨⟨x, hx⟩, rfl⟩
    rw [hr]
    exact hspan
  have hlower := cotangent_finrank_le_of_maximal_generators w hw
  have hsize : (Fintype.card s : ℕ∞) = (maximalIdeal A).spanFinrank := by
    rw [Set.coe_fintypeCard, hcard]
  have he : ((maximalIdeal A).spanFinrank : ℕ∞) = (n : ℕ∞) := le_antisymm hupper (by
    rw [← hsize]
    exact_mod_cast hlower)
  exact_mod_cast he

/-- The two standard numerical characterizations of local regularity
are equivalent; neither is a weakened substitute for regularity. -/
theorem local_regular_equality_iff_cotangent :
    (((maximalIdeal A).spanFinrank : WithBot ℕ∞) = ringKrullDim A) ↔
      (ringKrullDim A =
        (Module.finrank (ResidueField A) (CotangentSpace A) : WithBot ℕ∞)) := by
  rw [maximalIdeal_spanFinrank_eq_cotangent_finrank (A := A)]
  exact eq_comm

end
end E11Paper1
