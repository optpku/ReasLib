module

public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Ring

/-!
# Quadratic-affine functions

A quadratic-affine function on a finite real product, together with its
evaluation and its affine-minus-quadratic normalization.
-/

open Matrix

universe u

noncomputable section

/-- The quadratic-affine function
`x ↦ (1 / 2) xᵀ A x + bᵀ x + c` on a finite real product, specializing to a coordinate space
`ℝⁿ` for a finite index type. -/
public noncomputable def quadratic_affine_function {ι : Type u} [Fintype ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (c : ℝ) : (ι → ℝ) → ℝ :=
  fun x ↦ (1 / 2 : ℝ) * dotProduct x (A *ᵥ x) + dotProduct b x + c

/-- Evaluating `quadratic_affine_function A b c` at `x` gives
`(1 / 2) xᵀ A x + bᵀ x + c`. -/
@[simp] public theorem quadratic_affine_function_apply {ι : Type u} [Fintype ι]
    (A : Matrix ι ι ℝ) (b x : ι → ℝ) (c : ℝ) :
    quadratic_affine_function A b c x =
      (1 / 2 : ℝ) * dotProduct x (A *ᵥ x) + dotProduct b x + c := by
  classical
  rfl

/-- Rewriting the affine-minus-quadratic integrand
`yᵀ x - ((1 / 2) xᵀ A x + bᵀ x + c)` gives the quadratic objective
`-(1 / 2) xᵀ A x - (b - y)ᵀ x - c`. -/
public lemma quadraticAffineObjective_rewrite {ι : Type u} [Fintype ι]
    (A : Matrix ι ι ℝ) (b y x : ι → ℝ) (c : ℝ) :
    dotProduct y x - quadratic_affine_function A b c x =
      (-(1 / 2 : ℝ)) * dotProduct x (A *ᵥ x) - dotProduct (b - y) x - c := by
  rw [quadratic_affine_function_apply, sub_dotProduct]
  ring_nf

end
