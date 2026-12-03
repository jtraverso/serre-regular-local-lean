module

public import Mathlib
public import Mathlib.RingTheory.Regular.IsSMulRegular

@[expose] public section

namespace E11Paper1

open IsLocalRing
open scoped Pointwise

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 450000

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
