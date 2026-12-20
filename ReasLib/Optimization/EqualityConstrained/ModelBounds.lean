/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Uniform bounds for equality-constrained quadratic models

`SatisfiesModelBounds` expresses two uniform estimates along an iterate
sequence. A positive constant bounds the operator norms of the model
operators above, and a second positive constant bounds their quadratic
forms below by a multiple of the squared norm on each constraint adjoint
kernel. `HasUniformModelBounds` packages the existence of such constants.
-/

@[expose] public section

namespace EqualityConstrained

variable {Point Multiplier : Type*}
variable [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
variable [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier]
  [CompleteSpace Multiplier]

/-- The positive constants `mBar` and `MBar` bound the quadratic forms of `B k` below on
the kernels of the adjoints of `A (x k)` and the operator norms of `B k` above, respectively,
uniformly over all indices `k`. -/
def SatisfiesModelBounds
    (x : ℕ → Point)
    (A : Point → Multiplier →L[ℝ] Point)
    (B : ℕ → Point →L[ℝ] Point)
    (mBar MBar : ℝ) : Prop :=
  0 < mBar ∧
    0 < MBar ∧
    (∀ k : ℕ, ‖B k‖ ≤ MBar) ∧
    ∀ k : ℕ, ∀ d : Point,
      (A (x k)).adjoint d = 0 →
        mBar * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (B k d)

/-- The fixed model bounds are equivalent to positivity of both constants, the uniform
operator-norm bound, and the quadratic-form lower bound on each adjoint kernel. -/
theorem satisfiesModelBounds_iff
    (x : ℕ → Point)
    (A : Point → Multiplier →L[ℝ] Point)
    (B : ℕ → Point →L[ℝ] Point)
    (mBar MBar : ℝ) :
    SatisfiesModelBounds x A B mBar MBar ↔
      0 < mBar ∧
        0 < MBar ∧
        (∀ k : ℕ, ‖B k‖ ≤ MBar) ∧
        ∀ k : ℕ, ∀ d : Point,
          (A (x k)).adjoint d = 0 →
            mBar * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (B k d) :=
  Iff.rfl

/-- The models `B k` admit a common positive operator-norm upper bound and a common
positive quadratic-form lower bound on the kernels of the adjoints of `A (x k)`. -/
def HasUniformModelBounds
    (x : ℕ → Point)
    (A : Point → Multiplier →L[ℝ] Point)
    (B : ℕ → Point →L[ℝ] Point) : Prop :=
  ∃ mBar MBar : ℝ, SatisfiesModelBounds x A B mBar MBar

/-- Uniform model bounds are equivalent to the existence of positive constants `mBar`
and `MBar` satisfying the operator-norm and nullspace curvature inequalities at every index. -/
theorem hasUniformModelBounds_iff
    (x : ℕ → Point)
    (A : Point → Multiplier →L[ℝ] Point)
    (B : ℕ → Point →L[ℝ] Point) :
    HasUniformModelBounds x A B ↔
      ∃ mBar MBar : ℝ,
        0 < mBar ∧
          0 < MBar ∧
          (∀ k : ℕ, ‖B k‖ ≤ MBar) ∧
          ∀ k : ℕ, ∀ d : Point,
            (A (x k)).adjoint d = 0 →
              mBar * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (B k d) :=
  Iff.rfl

/-- Uniform model bounds yield a pair of positive constants that satisfy the operator-norm
upper bound and the nullspace curvature lower bound at every index. -/
theorem HasUniformModelBounds.exists_spec
    {x : ℕ → Point}
    {A : Point → Multiplier →L[ℝ] Point}
    {B : ℕ → Point →L[ℝ] Point}
    (h : HasUniformModelBounds x A B) :
    ∃ mBar MBar : ℝ,
      0 < mBar ∧
        0 < MBar ∧
        (∀ k : ℕ, ‖B k‖ ≤ MBar) ∧
        ∀ k : ℕ, ∀ d : Point,
          (A (x k)).adjoint d = 0 →
            mBar * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (B k d) :=
  (hasUniformModelBounds_iff x A B).1 h

end EqualityConstrained
