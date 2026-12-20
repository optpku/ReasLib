/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Real.Sign
public import ReasLib.Analysis.Calculus.Gradient.Hessian.Curvature
public import ReasLib.Optimization.LineSearch.DescentDirection

/-!
# Descent pairs and negative curvature

A descent pair combines two directions with nonpositive gradient pairings.
At a point of negative curvature, the second direction has a strictly
negative Hessian quadratic form. With a positive semidefinite Hessian,
the first direction gives strict descent and the second has zero
quadratic form. Where the gradient is differentiable, the absence of
descent pairs is equivalent to a zero gradient and a positive semidefinite
Hessian.

## References

* Wenyu Sun and Ya-Xiang Yuan, *Optimization Theory and Methods: Nonlinear Programming*
  (2006), Chapter 3.
-/

public section

noncomputable section

open scoped Gradient InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- An indefinite descent pair uses a negative curvature direction and nonpositive
first-order directional derivatives along both components. -/
structure IsIndefiniteDescentPairAt (f : E → ℝ) (x s d : E) : Prop where
  negative_curvature : IsNegativeCurvatureDirectionAt f x d
  inner_left_nonpos : inner ℝ s (gradient f x) ≤ 0
  inner_right_nonpos : inner ℝ d (gradient f x) ≤ 0

/-- The curvature component of an indefinite descent pair is strictly negative. -/
theorem IsIndefiniteDescentPairAt.hessianQuadratic_neg {f : E → ℝ} {x s d : E}
    (h : IsIndefiniteDescentPairAt f x s d) :
    hessianQuadraticAt f x d < 0 := by
  exact (isNegativeCurvatureDirectionAt_iff f x d).mp h.negative_curvature

/-- At a point where the gradient is differentiable and there is no negative curvature
direction, a descent pair consists of a strict descent direction and a direction with
nonpositive gradient pairing and zero Hessian quadratic value. -/
structure IsNonIndefiniteDescentPairAt (f : E → ℝ) (x s d : E) : Prop where
  not_indefinite : ¬IsIndefinitePoint f x
  gradient_differentiableAt : DifferentiableAt ℝ (gradient f) x
  left_descent : IsDescentDirectionAt f x s
  inner_right_nonpos : inner ℝ d (gradient f x) ≤ 0
  hessianQuadratic_eq_zero : hessianQuadraticAt f x d = 0

/-- The left component of a non-indefinite descent pair has strictly negative
gradient pairing. -/
theorem IsNonIndefiniteDescentPairAt.inner_left_neg {f : E → ℝ} {x s d : E}
    (h : IsNonIndefiniteDescentPairAt f x s d) :
    inner ℝ s (gradient f x) < 0 := by
  simpa [real_inner_comm] using h.left_descent.inner_gradient_neg

/-- A descent pair at `x` satisfies either the indefinite or the non-indefinite
descent-pair conditions. -/
@[expose]
def IsDescentPairAt (f : E → ℝ) (x s d : E) : Prop :=
  IsIndefiniteDescentPairAt f x s d ∨ IsNonIndefiniteDescentPairAt f x s d

/-- Every descent pair has nonpositive first-order pairing along `s`. -/
theorem IsDescentPairAt.inner_left_nonpos {f : E → ℝ} {x s d : E}
    (h : IsDescentPairAt f x s d) :
    inner ℝ s (gradient f x) ≤ 0 := by
  rcases h with h | h
  · exact h.inner_left_nonpos
  · exact le_of_lt h.inner_left_neg

/-- Every descent pair has nonpositive Hessian quadratic term along `d`. -/
theorem IsDescentPairAt.hessianQuadratic_nonpos {f : E → ℝ} {x s d : E}
    (h : IsDescentPairAt f x s d) :
    hessianQuadraticAt f x d ≤ 0 := by
  rcases h with h | h
  · exact le_of_lt h.hessianQuadratic_neg
  · simp [h.hessianQuadratic_eq_zero]

/-- Every indefinite point admits a descent pair by
choosing `s = -gradient f x` and orienting the negative-curvature direction so that its
first-order pairing is nonpositive. -/
theorem exists_descentPairAt_of_isIndefinitePoint {f : E → ℝ} {x : E}
    (h : IsIndefinitePoint f x) :
    ∃ s d : E, IsDescentPairAt f x s d := by
  rcases h with ⟨d, hd⟩
  rcases inner_gradient_nonpos_or_neg_nonpos f x d with hpair | hpair
  · refine ⟨-gradient f x, d, Or.inl ?_⟩
    refine
      { negative_curvature := hd
        inner_left_nonpos := ?_
        inner_right_nonpos := ?_ }
    · -- The steepest-descent choice always has nonpositive first-order pairing.
      exact inner_neg_gradient_nonpos f x
    · -- This is the chosen orientation of the negative-curvature direction.
      simpa [real_inner_comm] using hpair
  · refine ⟨-gradient f x, -d, Or.inl ?_⟩
    refine
      { negative_curvature := (show IsNegativeCurvatureDirectionAt f x d from hd).neg
        inner_left_nonpos := ?_
        inner_right_nonpos := ?_ }
    · -- The same steepest-descent estimate works in the flipped branch.
      exact inner_neg_gradient_nonpos f x
    · -- The sign choice makes the right pairing nonpositive after commuting the inner product.
      simpa [real_inner_comm] using hpair

/-- If the Hessian is positive semidefinite and the gradient is nonzero, the negative
gradient and the zero vector form a descent pair. -/
theorem isDescentPairAt_neg_gradient_zero_of_hessian_psd (f : E → ℝ) (x : E)
    (hpsd : HasPositiveSemidefiniteHessianAt f x) (hgrad : gradient f x ≠ 0) :
    IsDescentPairAt f x (-gradient f x) 0 := by
  -- Use the non-indefinite branch supplied by the positive-semidefinite Hessian.
  refine Or.inr
    { not_indefinite := not_isIndefinitePoint_of_hasPositiveSemidefiniteHessianAt hpsd
      gradient_differentiableAt := hpsd.1
      left_descent := ?_
      inner_right_nonpos := ?_
      hessianQuadratic_eq_zero := ?_ }
  · -- A nonzero gradient makes `-gradient f x` a strict descent direction.
    exact isDescentDirectionAt_neg_gradient_of_gradient_ne f x hgrad
  · -- The zero direction has zero first-order pairing.
    simp
  · -- The zero direction also has zero Hessian quadratic value.
    simp [hessianQuadraticAt]

/-- If `u` is a Hessian eigenvector with negative eigenvalue and nonzero gradient
pairing, the negative gradient and `u` scaled by the negative sign of that pairing form
a descent pair. -/
theorem isDescentPairAt_of_negative_eigenvector_nonorthogonal
    (f : E → ℝ) (x u : E) (μ : ℝ)
    (hμ : μ < 0) (hu_eigen : hessianAt f x u = μ • u)
    (hu_grad : inner ℝ u (gradient f x) ≠ 0) :
    IsDescentPairAt f x (-gradient f x)
      ((-(Real.sign (inner ℝ u (gradient f x)))) • u) := by
  let t := inner ℝ u (gradient f x)
  have ht_ne : t ≠ 0 := hu_grad
  have hu_ne : u ≠ 0 := by
    intro hu0
    exact hu_grad (by simp [hu0])
  have hneg_curv_u : IsNegativeCurvatureDirectionAt f x u :=
    isNegativeCurvatureDirectionAt_of_negative_eigenvector hμ hu_eigen hu_ne
  have hsign_sq : (-(Real.sign t)) ^ 2 = 1 := by
    -- A nonzero real sign is either `-1` or `1`, so its square is `1`.
    rcases Real.sign_apply_eq_of_ne_zero t ht_ne with hsign | hsign <;> simp [hsign]
  refine Or.inl
    { negative_curvature := ?_
      inner_left_nonpos := ?_
      inner_right_nonpos := ?_ }
  · -- Scaling by a unit sign preserves the negative quadratic value.
    rw [isNegativeCurvatureDirectionAt_iff, hessianQuadraticAt_smul, hsign_sq, one_mul]
    simpa [isNegativeCurvatureDirectionAt_iff] using hneg_curv_u
  · -- The left component is again the negative gradient.
    exact inner_neg_gradient_nonpos f x
  · -- The sign choice makes the first-order pairing equal to the negative absolute value.
    have hsign_nonneg : 0 ≤ Real.sign t * t := Real.sign_mul_nonneg t
    calc
      inner ℝ ((-(Real.sign t)) • u) (gradient f x) = -(Real.sign t * t) := by
        simp [t, mul_comm]
      _ ≤ 0 := by
        linarith

/-- If a nonzero Hessian eigenvector has negative eigenvalue and is orthogonal to the
gradient, either sign of the eigenvector forms a descent pair with the negative gradient. -/
theorem isDescentPairAt_of_negative_eigenvector_orthogonal
    (f : E → ℝ) (x u : E) (μ : ℝ)
    (hμ : μ < 0) (hu_eigen : hessianAt f x u = μ • u) (hu_ne : u ≠ 0)
    (hu_grad : inner ℝ u (gradient f x) = 0) :
    IsDescentPairAt f x (-gradient f x) u ∧
      IsDescentPairAt f x (-gradient f x) (-u) := by
  have hneg_curv_u : IsNegativeCurvatureDirectionAt f x u :=
    isNegativeCurvatureDirectionAt_of_negative_eigenvector hμ hu_eigen hu_ne
  constructor
  · refine Or.inl
      { negative_curvature := hneg_curv_u
        inner_left_nonpos := ?_
        inner_right_nonpos := ?_ }
    · -- The left component is again the negative gradient.
      exact inner_neg_gradient_nonpos f x
    · -- Orthogonality gives the required nonpositive pairing for `u`.
      simp [hu_grad]
  · refine Or.inl
      { negative_curvature := hneg_curv_u.neg
        inner_left_nonpos := ?_
        inner_right_nonpos := ?_ }
    · -- The left component is again the negative gradient.
      exact inner_neg_gradient_nonpos f x
    · -- Orthogonality is unchanged after negating the direction.
      have hgrad_comm : inner ℝ (gradient f x) u = 0 := by
        simpa [real_inner_comm] using hu_grad
      rw [real_inner_comm, inner_neg_right, hgrad_comm]
      simp

/-- Where the gradient is differentiable, there is no descent pair exactly when the
gradient vanishes and the Hessian is positive semidefinite. -/
theorem not_exists_descentPairAt_iff (f : E → ℝ) (x : E)
    (hHessian : DifferentiableAt ℝ (gradient f) x) :
    (¬ ∃ s d : E, IsDescentPairAt f x s d) ↔
      gradient f x = 0 ∧ HasPositiveSemidefiniteHessianAt f x := by
  constructor
  · intro hno
    have hnot_indef : ¬ IsIndefinitePoint f x := by
      -- Any indefinite point would yield a descent pair by the source construction.
      intro hindef
      rcases exists_descentPairAt_of_isIndefinitePoint hindef with ⟨s, d, hsd⟩
      exact hno ⟨s, d, hsd⟩
    have hpsd : HasPositiveSemidefiniteHessianAt f x :=
      hasPositiveSemidefiniteHessianAt_of_not_isIndefinitePoint hHessian hnot_indef
    have hgrad_zero : gradient f x = 0 := by
      by_contra hgrad_ne
      exact hno ⟨-gradient f x, 0, isDescentPairAt_neg_gradient_zero_of_hessian_psd f x hpsd hgrad_ne⟩
    exact ⟨hgrad_zero, hpsd⟩
  · rintro ⟨hgrad_zero, hpsd⟩ ⟨s, d, hsd⟩
    rcases hsd with hindef | hnonindef
    · -- Positive semidefiniteness rules out the indefinite branch.
      exact (not_isIndefinitePoint_of_hasPositiveSemidefiniteHessianAt hpsd)
        hindef.negative_curvature.isIndefinitePoint
    · -- Vanishing gradient contradicts the strict descent requirement in the non-indefinite branch.
      have : ¬ inner ℝ s (gradient f x) < 0 := by
        simp [hgrad_zero]
      exact this hnonindef.inner_left_neg
