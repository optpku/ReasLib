/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.Topology.Algebra.Module.Spaces.WeakBilin
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# The weak dual of finite real coordinate space

`WeakBilin.signedDotProductHomeomorph` sends a vector in `Fin n → ℝ` to the
linear functional that pairs its negative with the argument by the dot product.
It is a homeomorphism from the product topology on the coordinate space to the
topology of pointwise evaluation on its algebraic dual. The inverse recovers
each coordinate by negating the functional's value on the corresponding
standard basis vector.
-/

@[expose] public section

namespace WeakBilin

/-- The signed dot product identifies finite real coordinate space with its algebraic
dual endowed with the weak topology of pointwise evaluation. -/
noncomputable def signedDotProductHomeomorph (n : ℕ) :
    (Fin n → ℝ) ≃ₜ WeakBilin
      (LinearMap.applyₗ (R := ℝ) (M := Fin n → ℝ) (M₂ := ℝ)).flip where
  toEquiv := ((LinearEquiv.neg ℝ).trans (dotProductEquiv ℝ (Fin n))).toEquiv
  continuous_toFun := by
    apply continuous_of_continuous_eval
    intro x
    change Continuous (fun v : Fin n → ℝ => dotProductEquiv ℝ (Fin n) (-v) x)
    simp only [dotProductEquiv_apply_apply, dotProduct, Pi.neg_apply]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).neg.mul continuous_const
  continuous_invFun := by
    apply continuous_pi
    intro i
    change Continuous (fun φ : WeakBilin
      (LinearMap.applyₗ (R := ℝ) (M := Fin n → ℝ) (M₂ := ℝ)).flip =>
        -(show Module.Dual ℝ (Fin n → ℝ) from φ)
          (LinearMap.single ℝ (fun _ : Fin n => ℝ) i 1))
    exact (eval_continuous
      (LinearMap.applyₗ (R := ℝ) (M := Fin n → ℝ) (M₂ := ℝ)).flip
      (LinearMap.single ℝ (fun _ : Fin n => ℝ) i 1)).neg

/-- Forward application sends the negative coordinate vector to the dot-product functional. -/
@[simp] theorem signedDotProductHomeomorph_apply (n : ℕ) (v : Fin n → ℝ) :
    (signedDotProductHomeomorph n) v =
      (dotProductEquiv ℝ (Fin n) (-v) : Module.Dual ℝ (Fin n → ℝ)) := rfl

/-- Inverse application returns the negative of the dot-product coordinates. -/
@[simp] theorem signedDotProductHomeomorph_symm_apply (n : ℕ)
    (φ : WeakBilin (LinearMap.applyₗ (R := ℝ) (M := Fin n → ℝ) (M₂ := ℝ)).flip) :
    (signedDotProductHomeomorph n).symm φ = -((dotProductEquiv ℝ (Fin n)).symm φ) := rfl

end WeakBilin
