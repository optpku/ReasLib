/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import ReasLib.Analysis.Calculus.Gradient.Hessian

/-!
# Hessian quadratic forms and negative curvature

The Hessian quadratic form pairs a direction with its image under the derivative of the
gradient. Its change between two base points is bounded by the operator norm of the
Hessian difference times the squared norm of the direction.

A negative eigenvalue supplies a negative curvature direction. The predicate
`IsIndefinitePoint` means that some direction has a strictly negative quadratic value,
which also implies differentiability of the gradient. Where the gradient is differentiable,
positive semidefiniteness is equivalent to the absence of such directions.
-/

public section

noncomputable section

open scoped Gradient InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The Hessian operator at `x`, represented by `fderiv ℝ (gradient f) x`.
It is the derivative of the gradient where the gradient is differentiable, and zero
elsewhere by totalization of `fderiv`. -/
abbrev hessianAt (f : E → ℝ) (x : E) : E →L[ℝ] E :=
  fderiv ℝ (gradient f) x

/-- The derivative-of-gradient view agrees with the continuous linear Hessian operator. -/
theorem hessianAt_eq_hessian (f : E → ℝ) (x : E) :
    hessianAt f x = hessian f x :=
  (hessian_def f x).symm

/-- The quadratic form associated to `hessianAt f x`. -/
abbrev hessianQuadraticAt (f : E → ℝ) (x d : E) : ℝ :=
  inner ℝ d (hessianAt f x d)

/-- The direction-first Hessian quadratic value agrees with the real quadratic
evaluation of the continuous linear Hessian operator. -/
theorem hessianQuadraticAt_eq_reApplyInnerSelf (f : E → ℝ) (x d : E) :
    hessianQuadraticAt f x d = (hessian f x).reApplyInnerSelf d := by
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
  change inner ℝ d (hessianAt f x d) = inner ℝ (hessian f x d) d
  rw [hessianAt_eq_hessian, real_inner_comm]

/-- The difference of two Hessian quadratic values in direction `y` is bounded by the
operator-norm difference of the Hessians times `‖y‖²`. -/
lemma abs_sub_hessianQuadraticAt_le
    (f : E → ℝ) (z₁ z₂ y : E) :
    |hessianQuadraticAt f z₁ y - hessianQuadraticAt f z₂ y| ≤
      ‖hessianAt f z₁ - hessianAt f z₂‖ * ‖y‖ ^ (2 : ℕ) := by
  -- Rewrite the difference as a single inner product against the Hessian difference.
  calc
    |hessianQuadraticAt f z₁ y - hessianQuadraticAt f z₂ y|
        = |inner ℝ y ((hessianAt f z₁) y) - inner ℝ y ((hessianAt f z₂) y)| := by
          simp [hessianQuadraticAt]
    _ = |inner ℝ y ((hessianAt f z₁) y - (hessianAt f z₂) y)| := by
      rw [inner_sub_right]
    _ = |inner ℝ y ((hessianAt f z₁ - hessianAt f z₂) y)| := by
      simp
    _ ≤ ‖y‖ * ‖(hessianAt f z₁ - hessianAt f z₂) y‖ := by
      exact abs_real_inner_le_norm _ _
    _ ≤ ‖y‖ * (‖hessianAt f z₁ - hessianAt f z₂‖ * ‖y‖) := by
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = ‖hessianAt f z₁ - hessianAt f z₂‖ * ‖y‖ ^ (2 : ℕ) := by
      ring

/-- A point is indefinite when the Hessian quadratic form is strictly negative in
some direction. -/
@[expose]
def IsIndefinitePoint (f : E → ℝ) (x : E) : Prop :=
  ∃ d : E, hessianQuadraticAt f x d < 0

/-- A negative Hessian quadratic direction forces `gradient f` to be differentiable at `x`,
because the totalized fallback `fderiv` off differentiability is `0`, so the quadratic form
vanishes in every direction. -/
theorem IsIndefinitePoint.gradient_differentiableAt {f : E → ℝ} {x : E}
    (h : IsIndefinitePoint f x) :
    DifferentiableAt ℝ (gradient f) x := by
  by_contra hnot
  have hhessian : hessianAt f x = 0 := by
    simp [hessianAt, fderiv_zero_of_not_differentiableAt hnot]
  rcases h with ⟨d, hd⟩
  have hzero : hessianQuadraticAt f x d = 0 := by
    simp [hessianQuadraticAt, hhessian]
  have : ¬ hessianQuadraticAt f x d < 0 := by
    simp [hzero]
  exact this hd

/-- A point is indefinite exactly when it admits a direction with a strictly
negative Hessian quadratic value. -/
theorem isIndefinitePoint_iff (f : E → ℝ) (x : E) :
    IsIndefinitePoint f x ↔ ∃ d : E, hessianQuadraticAt f x d < 0 :=
  Iff.rfl

/-- A direction has negative curvature at `x` when its Hessian quadratic value
is strictly negative. -/
@[expose]
def IsNegativeCurvatureDirectionAt (f : E → ℝ) (x d : E) : Prop :=
  hessianQuadraticAt f x d < 0

/-- Negative curvature is equivalent to strict negativity of the Hessian quadratic value. -/
theorem isNegativeCurvatureDirectionAt_iff (f : E → ℝ) (x d : E) :
    IsNegativeCurvatureDirectionAt f x d ↔ hessianQuadraticAt f x d < 0 :=
  Iff.rfl

/-- A point with a negative curvature direction is indefinite. -/
theorem IsNegativeCurvatureDirectionAt.isIndefinitePoint {f : E → ℝ} {x d : E}
    (h : IsNegativeCurvatureDirectionAt f x d) :
    IsIndefinitePoint f x :=
  ⟨d, h⟩

/-- The quadratic form of a Hessian eigenvector is the eigenvalue times the squared norm. -/
theorem hessianQuadraticAt_eq_mul_normSq_of_eigenvector
    {f : E → ℝ} {x u : E} {μ : ℝ} (hu_eigen : hessianAt f x u = μ • u) :
    hessianQuadraticAt f x u = μ * ‖u‖ ^ 2 := by
  calc
    hessianQuadraticAt f x u = inner ℝ u (μ • u) := by simp [hessianQuadraticAt, hu_eigen]
    _ = μ * inner ℝ u u := by rw [inner_smul_right]
    _ = μ * ‖u‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]

/-- A negative Hessian eigenvector gives a negative curvature direction. -/
theorem isNegativeCurvatureDirectionAt_of_negative_eigenvector
    {f : E → ℝ} {x u : E} {μ : ℝ}
    (hμ : μ < 0) (hu_eigen : hessianAt f x u = μ • u) (hu_ne : u ≠ 0) :
    IsNegativeCurvatureDirectionAt f x u := by
  rw [isNegativeCurvatureDirectionAt_iff, hessianQuadraticAt_eq_mul_normSq_of_eigenvector hu_eigen]
  exact mul_neg_of_neg_of_pos hμ (pow_pos (norm_pos_iff.mpr hu_ne) 2)

/-- A negative Hessian eigenvalue makes the point indefinite in the quadratic-form sense. -/
theorem isIndefinitePoint_of_hasNegativeEigenvalue
    {f : E → ℝ} {x : E} {μ : ℝ}
    (hμ : μ < 0) (hμ_eigen : Module.End.HasEigenvalue (hessianAt f x).toLinearMap μ) :
    IsIndefinitePoint f x := by
  rcases hμ_eigen.exists_hasEigenvector with ⟨u, hu⟩
  exact IsNegativeCurvatureDirectionAt.isIndefinitePoint
    (isNegativeCurvatureDirectionAt_of_negative_eigenvector hμ hu.apply_eq_smul hu.2)

/-- The Hessian at `x` is positive semidefinite when the gradient is differentiable
at `x` and the Hessian quadratic form is nonnegative in every direction. -/
@[expose]
def HasPositiveSemidefiniteHessianAt (f : E → ℝ) (x : E) : Prop :=
  DifferentiableAt ℝ (gradient f) x ∧ ∀ d : E, 0 ≤ hessianQuadraticAt f x d

/-- A positive-semidefinite Hessian rules out
negative Hessian quadratic directions, hence rules out indefinite points. -/
theorem not_isIndefinitePoint_of_hasPositiveSemidefiniteHessianAt
    {f : E → ℝ} {x : E} (hpsd : HasPositiveSemidefiniteHessianAt f x) :
    ¬ IsIndefinitePoint f x := by
  -- A positive-semidefinite quadratic form cannot take a negative value.
  rintro ⟨d, hd⟩
  exact not_lt_of_ge (hpsd.2 d) hd

/-- Once the Hessian exists, the absence of
negative quadratic directions is exactly positive semidefiniteness. -/
theorem hasPositiveSemidefiniteHessianAt_of_not_isIndefinitePoint
    {f : E → ℝ} {x : E} (hHessian : DifferentiableAt ℝ (gradient f) x)
    (hnot : ¬ IsIndefinitePoint f x) :
    HasPositiveSemidefiniteHessianAt f x := by
  refine ⟨hHessian, ?_⟩
  intro d
  -- Convert the global non-indefinite hypothesis into a pointwise quadratic inequality.
  exact not_lt.mp (fun hd ↦ hnot ⟨d, hd⟩)

/-- The Hessian quadratic form scales by the square
of a real scalar. -/
theorem hessianQuadraticAt_smul {f : E → ℝ} {x d : E} {a : ℝ} :
    hessianQuadraticAt f x (a • d) = a ^ 2 * hessianQuadraticAt f x d := by
  simp only [hessianQuadraticAt_eq_reApplyInnerSelf, ContinuousLinearMap.reApplyInnerSelf_smul,
    Real.norm_eq_abs, sq_abs]

/-- Negating a direction preserves negative
curvature because the Hessian quadratic form is even. -/
theorem IsNegativeCurvatureDirectionAt.neg {f : E → ℝ} {x d : E}
    (h : IsNegativeCurvatureDirectionAt f x d) :
    IsNegativeCurvatureDirectionAt f x (-d) := by
  rw [isNegativeCurvatureDirectionAt_iff]
  simpa only [hessianQuadraticAt, map_neg, inner_neg_left, inner_neg_right, neg_neg] using
    (isNegativeCurvatureDirectionAt_iff f x d).mp h
