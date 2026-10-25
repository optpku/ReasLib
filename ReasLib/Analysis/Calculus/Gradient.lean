/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Mul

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
