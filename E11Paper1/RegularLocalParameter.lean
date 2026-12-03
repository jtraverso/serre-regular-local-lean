module

public import E11Paper1.RegularLocalDomain
public import Mathlib.RingTheory.Regular.IsSMulRegular

@[expose] public section

namespace E11Paper1

open IsLocalRing
open scoped Pointwise

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000

/-- Every element of a minimal system of parameters is regular, and quotienting
by it reduces both the dimension and the minimal number of generators by one. -/
theorem regularLocal_parameter_quotient {A : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {n : ℕ} {x : A}
    (hspan : (maximalIdeal A).spanFinrank = n + 1)
    (hdim : ringKrullDim A = ((n + 1 : ℕ) : WithBot ℕ∞))
    (hx : x ∈ maximalIdeal A) (hx2 : x ∉ maximalIdeal A ^ 2) :
    letI : Nontrivial (A ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr
      (by rw [Ne, Ideal.span_singleton_eq_top]; exact (mem_maximalIdeal x).mp hx)
    letI : IsLocalRing (A ⧸ Ideal.span {x}) :=
      .of_surjective' _ Ideal.Quotient.mk_surjective
    IsSMulRegular A x ∧ (maximalIdeal (A ⧸ Ideal.span {x})).spanFinrank = n ∧
      ringKrullDim (A ⧸ Ideal.span {x}) = (n : WithBot ℕ∞) := by
  haveI : Nontrivial (A ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr
    (by rw [Ne, Ideal.span_singleton_eq_top]; exact (mem_maximalIdeal x).mp hx)
  haveI : IsLocalRing (A ⧸ Ideal.span {x}) := .of_surjective' _ Ideal.Quotient.mk_surjective
  have hregular : ((maximalIdeal A).spanFinrank : WithBot ℕ∞) = ringKrullDim A := by
    rw [hspan, hdim]
  haveI : IsDomain A := isDomain_of_regular_local hregular
  have hx0 : x ≠ 0 := fun h => hx2 (h ▸ (maximalIdeal A ^ 2).zero_mem)
  refine ⟨?_, ?_⟩
  · exact mul_right_injective₀ hx0
  have hs := quotient_spanFinrank_le_of_notMem_sq hspan hx hx2
  have hl : ringKrullDim A ≤ ringKrullDim (A ⧸ Ideal.span {x}) + 1 := by
    have h := ringKrullDim_le_ringKrullDim_quotient_add_card ({x} : Finset A) (by
      intro y hy
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hy
      subst y
      rw [← Ideal.jacobson_bot, jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      exact hx)
    rw [Finset.coe_singleton, Finset.card_singleton] at h
    exact_mod_cast h
  have hu : ringKrullDim (A ⧸ Ideal.span {x}) ≤
      ((maximalIdeal (A ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) := by
    rw [← maximalIdeal_height_eq_ringKrullDim]
    exact_mod_cast Ideal.height_le_spanFinrank _ (maximalIdeal.isMaximal _).ne_top
  have hdle : ringKrullDim (A ⧸ Ideal.span {x}) ≤ (n : WithBot ℕ∞) :=
    hu.trans (by exact_mod_cast hs)
  have hnonneg := ringKrullDim_nonneg_of_nontrivial (R := A ⧸ Ideal.span {x})
  obtain ⟨d, hd⟩ : ∃ d : ℕ, ringKrullDim (A ⧸ Ideal.span {x}) = d := by
    generalize ringKrullDim (A ⧸ Ideal.span {x}) = e at hdle hnonneg
    induction e using WithBot.recBotCoe with
    | bot => simp at hnonneg
    | coe e =>
      induction e using ENat.recTopCoe with
      | top =>
        have htop : (⊤ : ℕ∞) ≤ (n : ℕ∞) := WithBot.coe_le_coe.mp hdle
        exact (ENat.coe_ne_top n (top_le_iff.mp htop)).elim
      | coe d => exact ⟨d, rfl⟩
  rw [hd, hdim] at hl
  rw [hd] at hu ⊢
  norm_cast at hl hu ⊢
  omega

/-- In a finite free presentation this applies to the syzygy inclusion:
reduction modulo a regular element of the quotient keeps that inclusion injective. -/
theorem quotSMulTop_map_injective_of_regular_cokernel
    {R M N P : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hf : Function.Injective f) (hfg : Function.Exact f g)
    {x : R} (hx : IsSMulRegular P x) :
    Function.Injective (QuotSMulTop.map x f) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro u hu
  obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective (x • (⊤ : Submodule R M)) u
  change (Submodule.Quotient.mk (f m) : QuotSMulTop x N) = 0 at hu
  obtain ⟨n, _, hn⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
    ((Submodule.Quotient.mk_eq_zero _).mp hu)
  have hgn : g n = 0 := by
    apply hx
    change x • g n = x • (0 : P)
    rw [← map_smul, hn, (hfg (f m)).mpr ⟨m, rfl⟩, smul_zero]
  obtain ⟨m', hm'⟩ := (hfg n).mp hgn
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr ⟨m', Submodule.mem_top, ?_⟩
  apply hf
  rw [map_smul, hm', hn]

end E11Paper1
