/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Product rule and vanishing gradients

For real-valued functions on a complete real inner-product space, the gradient of
a product is the sum of the two gradients weighted by the other factor's value.
On finite-dimensional Euclidean spaces the module packages this identity with
pointwise and global differentiability of the product. For a function differentiable
at a point, it also identifies `HasGradientAt f 0 x` with `gradient f x = 0`.
-/

@[expose] public section

/-- The gradient of a product of two real-valued functions differentiable at a point is
the sum of each function's gradient scaled by the other function's value. -/
theorem gradient_mul
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f g : H → ℝ} {x : H}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y => f y * g y) x =
      g x • gradient f x + f x • gradient g x := by
  calc
    gradient (fun y => f y * g y) x
        = (InnerProductSpace.toDual ℝ H).symm
            (fderiv ℝ (fun y => f y * g y) x) := rfl
    _ = (InnerProductSpace.toDual ℝ H).symm
          (f x • fderiv ℝ g x + g x • fderiv ℝ f x) := by
          rw [fderiv_fun_mul hf hg]
    _ = f x • gradient g x + g x • gradient f x := by
          simp [gradient]
    _ = g x • gradient f x + f x • gradient g x := add_comm _ _

/-- If two real-valued functions on a Euclidean space are differentiable at a point,
their product is differentiable there and its gradient is the sum of each gradient
scaled by the other function's value. If both functions are differentiable everywhere,
their product is differentiable everywhere and the identity holds at every point. -/
theorem gradient_product
    {n : ℕ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    :
    (∀ x : EuclideanSpace ℝ (Fin n),
      DifferentiableAt ℝ f x → DifferentiableAt ℝ g x →
        DifferentiableAt ℝ (fun y => f y * g y) x ∧
          gradient (fun y => f y * g y) x =
            g x • gradient f x + f x • gradient g x) ∧
    ((Differentiable ℝ f ∧ Differentiable ℝ g) →
      Differentiable ℝ (fun y => f y * g y) ∧
        ∀ y : EuclideanSpace ℝ (Fin n),
          gradient (fun z => f z * g z) y =
            g y • gradient f y + f y • gradient g y) := by
  constructor
  · intro x hf hg
    exact ⟨hf.mul hg, gradient_mul hf hg⟩
  · rintro ⟨hf, hg⟩
    exact ⟨hf.mul hg, fun x => gradient_mul (hf x) (hg x)⟩

/-- For a real-valued function differentiable at a point of a complete real inner-product
space, having zero gradient at that point is equivalent to its canonical gradient being zero. -/
theorem hasGradientAt_zero_iff_gradient_eq_zero
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {xBar : E} (hf : DifferentiableAt ℝ f xBar) :
    HasGradientAt f 0 xBar ↔ gradient f xBar = 0 := by
  constructor
  · intro h
    simpa using h.gradient
  · intro h
    convert hf.hasGradientAt using 1
    exact h.symm
