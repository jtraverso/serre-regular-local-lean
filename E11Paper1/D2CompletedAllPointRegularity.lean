module

public import E11Paper1.ResidueProjectiveParameter
public import E11Paper1.RegularLocalParameterLift

@[expose] public section

namespace E11Paper1

open CategoryTheory IsLocalRing Module TensorProduct
open scoped TensorProduct nonZeroDivisors

universe u

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

/-- A finite module admits a finite free presentation for which each
coefficient of each vector in the kernel lies in the maximal ideal. -/
private theorem exists_minimal_free_presentation
    {R M : Type u} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] :
    ∃ (ι : Type u) (_ : Finite ι) (g : (ι →₀ R) →ₗ[R] M),
      Function.Surjective g ∧ ∀ a ∈ LinearMap.ker g, ∀ i, a i ∈ maximalIdeal R := by
  classical
  let k := ResidueField R
  let ι := Module.Free.ChooseBasisIndex k (k ⊗[R] M)
  let b : _root_.Module.Basis ι k (k ⊗[R] M) := Module.Free.chooseBasis _ _
  have hfinite : Finite ι := Module.Finite.finite_basis b
  choose v hv using fun j => TensorProduct.mk_surjective R M k residue_surjective (b j)
  let g := Finsupp.linearCombination R v
  refine ⟨ι, hfinite, g, ?_, ?_⟩
  · rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    exact span_eq_top_of_tmul_eq_basis v b hv
  · intro a ha i
    let t := TensorProduct.mk R k M 1
    let l := ((Finsupp.lapply i).comp b.repr.toLinearMap).restrictScalars R
    let c := (Algebra.linearMap R k).comp (Finsupp.lapply i)
    have he : l.comp (t.comp g) = c := by
      apply Finsupp.lhom_ext
      intro j r
      have ht : t (g (Finsupp.single j r)) = (residue R r) • b j := by
        rw [show g (Finsupp.single j r) = r • v j from Finsupp.linearCombination_single R r j]
        change (1 : k) ⊗ₜ[R] (r • v j) = _
        rw [TensorProduct.tmul_smul]
        calc
          r • ((1 : k) ⊗ₜ[R] v j) = r • b j := congrArg (r • ·) (hv j)
          _ = (residue R r) • b j := (IsScalarTower.algebraMap_smul k r (b j)).symm
      change (b.repr (t (g (Finsupp.single j r)))) i = residue R (Finsupp.single j r i)
      rw [ht, map_smul, _root_.Module.Basis.repr_self, Finsupp.smul_apply]
      by_cases hij : j = i
      · subst j
        simp
      · simp [hij]
    have hb := LinearMap.congr_fun he a
    change (b.repr (t (g a))) i = residue R (a i) at hb
    rw [LinearMap.mem_ker.mp ha, map_zero, map_zero, Finsupp.zero_apply] at hb
    exact (residue_eq_zero_iff _).mp hb.symm

/-- In the presence of a nonzero socle element, a finite module of finite
projective dimension over a Noetherian local ring is projective. -/
private theorem projective_of_finite_pd_of_nonzero_socle
    {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {z : R} (hz : z ≠ 0) (hzm : ∀ a ∈ maximalIdeal R, a * z = 0) (n : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasProjectiveDimensionLT (ModuleCat.of R M) (n + 1) →
      Projective (ModuleCat.of R M) := by
  induction n with
  | zero =>
    intro M _ _ _ h
    exact projective_iff_hasProjectiveDimensionLT_one.mpr h
  | succ n ih =>
    intro M _ _ _ h
    obtain ⟨ι, hι, g, hg, hmin⟩ := exists_minimal_free_presentation (R := R) (M := M)
    letI : Finite ι := hι
    let F := ι →₀ R
    let K := LinearMap.ker g
    let f := K.subtype
    let S : ShortComplex (ModuleCat.{u} R) := ShortComplex.mk
      (ModuleCat.ofHom (X := K) (Y := F) f) (ModuleCat.ofHom (X := F) (Y := M) g) (by
      ext a; exact a.2)
    have hS : S.ShortExact := {
      exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).mpr
        g.exact_subtype_ker_map
      mono_f := (ModuleCat.mono_iff_injective S.f).mpr Subtype.val_injective
      epi_g := (ModuleCat.epi_iff_surjective S.g).mpr hg }
    have hK := (hS.hasProjectiveDimensionLT_X₃_iff n
      (inferInstanceAs (Projective (ModuleCat.of R F)))).mp h
    letI : Module.Finite R K := inferInstance
    haveI : Projective (ModuleCat.of R K) := ih K hK
    haveI : Module.Projective R K := ModuleCat.projective_of_module_projective (ModuleCat.of R K)
    haveI : Module.Free R K := Module.free_of_flat_of_isLocalRing (R := R) (P := K)
    have hkill (a : K) : z • a = 0 := by
      apply Subtype.ext
      ext i
      change z * (a : F) i = 0
      rw [mul_comm]
      exact hzm _ (hmin a a.2 i)
    let b := Module.Free.chooseBasis R K
    haveI : IsEmpty (Module.Free.ChooseBasisIndex R K) := ⟨fun i => hz (by
      have hh := congrArg (fun a : K => (b.repr a) i) (hkill (b i))
      simpa [b, map_smul] using hh)⟩
    haveI : Subsingleton K := b.repr.injective.subsingleton
    have hi : Function.Injective g := LinearMap.ker_eq_bot.mp (by
      apply LinearMap.ker_eq_bot'.mpr
      intro a ha
      exact congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : K) 0))
    let e := LinearEquiv.ofBijective g ⟨hi, hg⟩
    haveI : Module.Projective R M := Module.Projective.of_equiv e
    infer_instance

/-- The Auslander–Buchsbaum–Serre implication: finite projective dimension
of the residue field forces a Noetherian local ring to be regular. -/
theorem regularLocal_of_residue_hasProjectiveDimensionLT (n : ℕ) :
    ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
      HasProjectiveDimensionLT (ModuleCat.of R (ResidueField R)) (n + 1) →
      ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R := by
  have field_case (R : Type u) [CommRing R] [IsLocalRing R] (hf : IsField R) :
      ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R := by
    simp only [isField_iff_maximalIdeal_eq.mp hf, Submodule.spanFinrank_bot, Nat.cast_zero,
      ringKrullDim_eq_zero_of_isField hf]
  induction n with
  | zero =>
    intro R _ _ _ h
    exact field_case R (isField_of_residue_hasProjectiveDimensionLT_one h)
  | succ n ih =>
    intro R _ _ _ h
    by_cases hf : IsField R
    · exact field_case R hf
    have hsocle (a : R) (ha : ∀ b ∈ maximalIdeal R, b * a = 0) : a = 0 := by
      by_contra hz
      have hp := projective_of_finite_pd_of_nonzero_socle hz ha (n + 1) (ResidueField R) h
      exact hf (isField_of_residue_hasProjectiveDimensionLT_one
        (projective_iff_hasProjectiveDimensionLT_one.mp hp))
    obtain ⟨x, hx, hx2, hxreg⟩ := exists_regular_minimal_parameter_of_zero_socle hf hsocle
    have hxR : IsSMulRegular R x := isSMulRegular_iff_right_eq_zero_of_smul.mpr (fun a hzero =>
      hxreg.1 a hzero)
    let Q := R ⧸ Ideal.span {x}
    letI : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr
      (by rw [Ne, Ideal.span_singleton_eq_top]; exact (mem_maximalIdeal x).mp hx)
    letI : IsLocalRing Q := .of_surjective' _ Ideal.Quotient.mk_surjective
    have hQ := residue_hasProjectiveDimensionLT_parameter_quotient hx hx2 hxR n h
    exact regularLocal_of_regular_parameter_quotient hx hxreg (ih Q hQ)

end E11Paper1
