/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Counterexamples/TensorProduct.lean
-/

module

public import Mathlib.Algebra.Field.ZMod
public import ReasLib.Algebra.Ring.ULift
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Failure of left exactness for tensor products
-/

@[expose] public section

universe u v v' w

namespace TensorProduct

/-- Tensoring multiplication by two on the integers with `ℤ/2ℤ` kills a
nonzero element. Hence right tensoring need not preserve exactness. -/
@[stacks 00DH]
theorem not_forall_exact_rTensor :
    ¬ ∀ (R : Type u) (_ : CommRing R) (M₁ : Type v)
      (M₂ M₃ : Type v') (N : Type w)
      (_ : AddCommGroup M₁) (_ : Module R M₁)
      (_ : AddCommGroup M₂) (_ : Module R M₂)
      (_ : AddCommGroup M₃) (_ : Module R M₃)
      (_ : AddCommGroup N) (_ : Module R N)
      (f : M₁ →ₗ[R] M₂) (g : M₂ →ₗ[R] M₃),
      Function.Exact f g →
      Function.Exact (f.rTensor N) (g.rTensor N) := by
  have : Nontrivial (TensorProduct (ULift.{u, 0} ℤ) (ULift.{v', 0} ℤ) (ULift.{w, 0} (ZMod 2))) :=
    (TensorProduct.congr (ULift.moduleEquiv.trans ULift.moduleEquiv.symm)
        (LinearEquiv.refl (ULift.{u, 0} ℤ) (ULift.{w, 0} (ZMod 2))) ≪≫ₗ
      TensorProduct.lid (ULift.{u, 0} ℤ) (ULift.{w, 0} (ZMod 2))).toEquiv.nontrivial
  simp_rw [not_forall]
  use ULift.{u, 0} ℤ, inferInstance, PUnit, ULift ℤ, ULift ℤ, ULift (ZMod 2), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, 0, (2 : ℤ) • LinearMap.id (R := ULift.{u, 0} ℤ), ?_, ?_
  · simp [← LinearMap.ker_eq_bot, SetLike.ext_iff, mul_eq_zero (M₀ := ULift.{v', 0} ℤ),
      (by grind : 2 ≠ (0 : ULift.{v', 0} ℤ))]
  · simp only [Function.Exact, zsmul_eq_mul, Int.cast_ofNat, LinearMap.rTensor_zero, Set.mem_range,
      LinearMap.zero_apply, exists_const, not_forall]
    use 1 ⊗ₜ 1
    simp only [LinearMap.rTensor_tmul, Module.End.mul_apply, LinearMap.id_coe, id_eq,
      Module.End.ofNat_apply, nsmul_eq_mul, Nat.cast_ofNat, mul_one]
    rw [← Algebra.TensorProduct.one_def]
    simp only [zero_ne_one, iff_false, ne_eq, not_not]
    rw [← Int.cast_two, ← zsmul_one, TensorProduct.smul_tmul]
    simp [show (2 : ULift.{w} (ZMod 2)) = 0 by rfl]

end TensorProduct
