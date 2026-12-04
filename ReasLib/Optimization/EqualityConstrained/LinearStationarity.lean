/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import ReasLib.Analysis.InnerProductSpace.MetricProjection.Variational
public import ReasLib.Optimization.EqualityConstrained.LinearProblem
public import ReasLib.Optimization.Constraints.LinearEquality.Geometry
public import ReasLib.LinearAlgebra.Matrix.Euclidean.Adjoint

/-! # Stationarity on a linear equality constraint set

The transpose kernel describes feasible displacements. Its orthogonal complement consists of
constraint multipliers' images, which characterize fixed points of projected gradient steps.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped InnerProductSpace

variable {n m : ℕ}


namespace LinearEqualityConstrainedProblem

/-- The feasible set `problem.feasibleSet` is complete. -/
theorem isComplete_feasibleSet
    (problem : LinearEqualityConstrainedProblem n m) :
    IsComplete problem.feasibleSet := by
  simpa [feasibleSet] using
    isComplete_linearlyConstrainedFeasibleSet
      problem.constraintMatrix
      problem.constraintTarget

/-- The feasible set `problem.feasibleSet` is convex. -/
theorem convex_feasibleSet
    (problem : LinearEqualityConstrainedProblem n m) :
    Convex ℝ problem.feasibleSet := by
  simpa [feasibleSet] using
    convex_linearlyConstrainedFeasibleSet
      problem.constraintMatrix
      problem.constraintTarget

/-- Projecting `x + v` onto the affine feasible set and subtracting the feasible base point
`x` gives the orthogonal projection of `v` onto the kernel of the transpose constraint map. -/
lemma projection_sub_eq_kernel_starProjection
    (problem : LinearEqualityConstrainedProblem n m)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ problem) (v : EuclideanSpace ℝ (Fin n)) :
    nearestPointProjection
        problem.feasibleSet
        ⟨x, hx⟩
        problem.isComplete_feasibleSet
        problem.convex_feasibleSet
        (x + v) - x =
      (LinearMap.ker (Matrix.toEuclideanLin problem.constraintMatrix.transpose)).starProjection
        v := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.ker (Matrix.toEuclideanLin problem.constraintMatrix.transpose)
  let projection :=
    nearestPointProjection
      problem.feasibleSet
      ⟨x, hx⟩
      problem.isComplete_feasibleSet
      problem.convex_feasibleSet
      (x + v)
  have hprojection_mem : projection ∈ problem := by
    -- The nearest-point projection stays in the affine feasible set.
    exact
      nearestPointProjection_mem
        problem.feasibleSet
        ⟨x, hx⟩
        problem.isComplete_feasibleSet
        problem.convex_feasibleSet
        (x + v)
  have hprojection_sub_mem : projection - x ∈ K := by
    -- Two feasible points differ by a direction in the linear constraint kernel.
    change
      Matrix.toEuclideanLin problem.constraintMatrix.transpose (projection - x) = 0
    have hprojection_eq :
        Matrix.toEuclideanLin problem.constraintMatrix.transpose projection =
          problem.constraintTarget := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congrArg (WithLp.toLp 2) ((problem.mem_feasibleSet_iff projection).1 hprojection_mem)
    have hx_eq :
        Matrix.toEuclideanLin problem.constraintMatrix.transpose x =
          problem.constraintTarget := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congrArg (WithLp.toLp 2) ((problem.mem_feasibleSet_iff x).1 hx)
    rw [LinearMap.map_sub, hprojection_eq, hx_eq, sub_self]
  have hresidual_mem : (v - (projection - x)) ∈ Kᗮ := by
    refine (Submodule.mem_orthogonal' K (v - (projection - x))).2 ?_
    intro d hd
    have hprojection_add_mem : projection + d ∈ problem := by
      -- Adding a kernel direction preserves the affine feasibility equation.
      have hprojection_eq :
          Matrix.toEuclideanLin problem.constraintMatrix.transpose projection =
            problem.constraintTarget := by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
          congrArg (WithLp.toLp 2) ((problem.mem_feasibleSet_iff projection).1 hprojection_mem)
      have hprojection_add_eq :
          Matrix.toEuclideanLin problem.constraintMatrix.transpose (projection + d) =
            problem.constraintTarget := by
        calc
          Matrix.toEuclideanLin problem.constraintMatrix.transpose (projection + d)
              =
                Matrix.toEuclideanLin problem.constraintMatrix.transpose projection +
                  Matrix.toEuclideanLin problem.constraintMatrix.transpose d := by
                    simp
          _ = problem.constraintTarget := by
                simp [hprojection_eq, show
                  Matrix.toEuclideanLin problem.constraintMatrix.transpose d = 0 from by
                    simpa [K] using hd]
      exact (problem.mem_feasibleSet_iff (projection + d)).2 <| by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
          congrArg WithLp.ofLp hprojection_add_eq
    have hprojection_sub_mem : projection - d ∈ problem := by
      -- The opposite kernel direction stays feasible for the same reason.
      have hprojection_eq :
          Matrix.toEuclideanLin problem.constraintMatrix.transpose projection =
            problem.constraintTarget := by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
          congrArg (WithLp.toLp 2) ((problem.mem_feasibleSet_iff projection).1 hprojection_mem)
      have hprojection_sub_eq :
          Matrix.toEuclideanLin problem.constraintMatrix.transpose (projection - d) =
            problem.constraintTarget := by
        calc
          Matrix.toEuclideanLin problem.constraintMatrix.transpose (projection - d)
              =
                Matrix.toEuclideanLin problem.constraintMatrix.transpose projection -
                  Matrix.toEuclideanLin problem.constraintMatrix.transpose d := by
                    simp
          _ = problem.constraintTarget := by
                simp [hprojection_eq, show
                  Matrix.toEuclideanLin problem.constraintMatrix.transpose d = 0 from by
                    simpa [K] using hd]
      exact (problem.mem_feasibleSet_iff (projection - d)).2 <| by
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
          congrArg WithLp.ofLp hprojection_sub_eq
    have hplus_le :
        inner ℝ ((x + v) - projection) d ≤ 0 := by
      -- The projection variational inequality against `projection + d` gives one sign.
      simpa [projection, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        real_inner_sub_nearestPointProjection_le_zero
          problem.feasibleSet
          ⟨x, hx⟩
          problem.isComplete_feasibleSet
          problem.convex_feasibleSet
          (x + v)
          (projection + d)
          hprojection_add_mem
    have hminus_le :
        inner ℝ ((x + v) - projection) (-d) ≤ 0 := by
      -- Applying the same inequality to `projection - d` forces the opposite sign.
      simpa [projection, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        real_inner_sub_nearestPointProjection_le_zero
          problem.feasibleSet
          ⟨x, hx⟩
          problem.isComplete_feasibleSet
          problem.convex_feasibleSet
          (x + v)
          (projection - d)
          hprojection_sub_mem
    have hnonneg : 0 ≤ inner ℝ ((x + v) - projection) d := by
      exact neg_nonpos.mp (by simpa [inner_neg_right] using hminus_le)
    have hzero : inner ℝ ((x + v) - projection) d = 0 :=
      le_antisymm hplus_le hnonneg
    -- Rewrite the residual into the star-projection normal form.
    simpa [projection, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hzero
  -- The kernel component with orthogonal residual is uniquely the star projection.
  simpa [K, projection] using
    (K.eq_starProjection_of_mem_orthogonal
      hprojection_sub_mem
      hresidual_mem).symm

/-- For a positive projected-gradient step, the projection is
fixed exactly when every feasible displacement has nonnegative pairing with the direction `g`. -/
lemma projection_fixed_iff_nonnegative_pairing
    (problem : LinearEqualityConstrainedProblem n m) (xStar : EuclideanSpace ℝ (Fin n))
    (hxStar : xStar ∈ problem.feasibleSet) (g : EuclideanSpace ℝ (Fin n)) {α : ℝ} (hα : 0 < α) :
    nearestPointProjection
        problem.feasibleSet
        ⟨xStar, hxStar⟩
        problem.isComplete_feasibleSet
        problem.convex_feasibleSet
        (xStar - α • g) = xStar ↔
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ problem.feasibleSet → 0 ≤ inner ℝ (x - xStar) g := by
  exact nearestPointProjection_sub_smul_eq_iff _ _ _ _ hxStar g hα

/-- The variational inequality
`0 ≤ ⟪x - xStar, g⟫` on the affine feasible set is equivalent to `g` lying in the range of the
constraint matrix. -/
lemma exists_multiplier_iff_nonnegative_pairing
    (problem : LinearEqualityConstrainedProblem n m) (xStar : EuclideanSpace ℝ (Fin n))
    (hxStar : xStar ∈ problem.feasibleSet) (g : EuclideanSpace ℝ (Fin n)) :
    (∃ multiplier : EuclideanSpace ℝ (Fin m),
      g = Matrix.toEuclideanLin problem.constraintMatrix multiplier) ↔
      ∀ x : EuclideanSpace ℝ (Fin n), x ∈ problem.feasibleSet → 0 ≤ inner ℝ (x - xStar) g := by
  constructor
  · rintro ⟨multiplier, hg⟩ x hx
    have hx_lin :
        Matrix.toEuclideanLin problem.constraintMatrix.transpose x =
          problem.constraintTarget := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congrArg (WithLp.toLp 2) ((problem.mem_feasibleSet_iff x).1 hx)
    have hxStar_lin :
        Matrix.toEuclideanLin problem.constraintMatrix.transpose xStar =
          problem.constraintTarget := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congrArg (WithLp.toLp 2) ((problem.mem_feasibleSet_iff xStar).1 hxStar)
    have hker :
        Matrix.toEuclideanLin problem.constraintMatrix.transpose (x - xStar) = 0 := by
      calc
        Matrix.toEuclideanLin problem.constraintMatrix.transpose (x - xStar)
            = Matrix.toEuclideanLin problem.constraintMatrix.transpose x -
                Matrix.toEuclideanLin problem.constraintMatrix.transpose xStar := by
                  simp
        _ = 0 := by simp [hx_lin, hxStar_lin]
    have hinner_zero :
        inner ℝ (x - xStar) (Matrix.toEuclideanLin problem.constraintMatrix multiplier) = 0 := by
      calc
        inner ℝ (x - xStar) (Matrix.toEuclideanLin problem.constraintMatrix multiplier)
            = inner ℝ
                (Matrix.toEuclideanLin problem.constraintMatrix.transpose (x - xStar))
                multiplier := by
                  rw [inner_matrix_action_eq_inner_transpose_action]
        _ = 0 := by simp [hker]
    simpa [hg, hinner_zero]
  · intro hpair
    have hxStar_lin :
        Matrix.toEuclideanLin problem.constraintMatrix.transpose xStar =
          problem.constraintTarget := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congrArg (WithLp.toLp 2) ((problem.mem_feasibleSet_iff xStar).1 hxStar)
    have horth :
        ∀ d : EuclideanSpace ℝ (Fin n),
          Matrix.toEuclideanLin problem.constraintMatrix.transpose d = 0 →
            inner ℝ d g = 0 := by
      intro d hd
      have hxAdd : xStar + d ∈ problem.feasibleSet := by
        have hxAdd_eq :
            Matrix.toEuclideanLin problem.constraintMatrix.transpose (xStar + d) =
              problem.constraintTarget := by
          calc
            Matrix.toEuclideanLin problem.constraintMatrix.transpose (xStar + d)
                = Matrix.toEuclideanLin problem.constraintMatrix.transpose xStar +
                    Matrix.toEuclideanLin problem.constraintMatrix.transpose d := by
                      simp
            _ = problem.constraintTarget := by simp [hxStar_lin, hd]
        refine (problem.mem_feasibleSet_iff (xStar + d)).2 ?_
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
          congrArg WithLp.ofLp hxAdd_eq
      have hxSub : xStar - d ∈ problem.feasibleSet := by
        have hxSub_eq :
            Matrix.toEuclideanLin problem.constraintMatrix.transpose (xStar - d) =
              problem.constraintTarget := by
          calc
            Matrix.toEuclideanLin problem.constraintMatrix.transpose (xStar - d)
                = Matrix.toEuclideanLin problem.constraintMatrix.transpose xStar -
                    Matrix.toEuclideanLin problem.constraintMatrix.transpose d := by
                      simp
            _ = problem.constraintTarget := by simp [hxStar_lin, hd]
        refine (problem.mem_feasibleSet_iff (xStar - d)).2 ?_
        simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
          congrArg WithLp.ofLp hxSub_eq
      have hnonneg_add : 0 ≤ inner ℝ d g := by
        simpa [sub_eq_add_neg] using hpair (xStar + d) hxAdd
      have hnonneg_sub : 0 ≤ inner ℝ (-d) g := by
        simpa [sub_eq_add_neg] using hpair (xStar - d) hxSub
      have hnonpos : inner ℝ d g ≤ 0 := by
        simpa [inner_neg_left] using hnonneg_sub
      exact le_antisymm hnonpos hnonneg_add
    rcases
      exists_in_range_transpose_of_orthogonal_ker
        problem.constraintMatrix.transpose g horth with
      ⟨multiplier, hmultiplier⟩
    refine ⟨multiplier, ?_⟩
    exact by simpa [Matrix.transpose_transpose] using hmultiplier.symm

/-- For a feasible point `xStar` of a linearly equality-constrained
problem with `problem.objective` differentiable at `xStar`, there exists a multiplier vector
such that `∇ f(xStar) = A λ` if and only if there exists `δBar > 0`
such that the nearest-point projection of `xStar - α • ∇ f(xStar)` onto the feasible set of
`problem` is again `xStar` for every `α ∈ [0, δBar]`. -/
-- `DifferentiableAt.hasGradientAt` is the semantic bridge ensuring that the displayed
-- `gradient problem.objective xStar` denotes the actual gradient at `xStar`.
theorem exists_multiplier_iff_projection_fixedPoint
    (problem : LinearEqualityConstrainedProblem n m) (xStar : EuclideanSpace ℝ (Fin n))
    (hxStar : xStar ∈ problem.feasibleSet)
    (hDiff : DifferentiableAt ℝ problem.objective xStar) :
    (∃ multiplier : EuclideanSpace ℝ (Fin m),
      gradient problem.objective xStar = problem.constraintMatrix.mulVec multiplier) ↔
      ∃ δBar : ℝ,
        0 < δBar ∧
          ∀ α ∈ Set.Icc (0 : ℝ) δBar,
            nearestPointProjection
                problem.feasibleSet
                ⟨xStar, hxStar⟩
                problem.isComplete_feasibleSet
                problem.convex_feasibleSet
                (xStar - α • gradient problem.objective xStar) = xStar := by
  constructor
  · intro hmultiplier
    rcases hmultiplier with ⟨multiplier, hmultiplier⟩
    have hmultiplier' :
        ∃ multiplier : EuclideanSpace ℝ (Fin m),
          gradient problem.objective xStar =
            Matrix.toEuclideanLin problem.constraintMatrix multiplier := by
      refine ⟨multiplier, ?_⟩
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
        congrArg (WithLp.toLp 2) hmultiplier
    have hpair :
        ∀ x : EuclideanSpace ℝ (Fin n), x ∈ problem.feasibleSet → 0 ≤ inner ℝ (x - xStar) (gradient problem.objective xStar) :=
      (exists_multiplier_iff_nonnegative_pairing problem xStar hxStar
        (gradient problem.objective xStar)).1 hmultiplier'
    refine ⟨1, zero_lt_one, ?_⟩
    intro α hα
    rcases hα with ⟨hα_nonneg, hα_le⟩
    rcases eq_or_lt_of_le hα_nonneg with rfl | hα_pos
    · -- The zero step is fixed because `xStar` is already feasible.
      simpa using
        nearestPointProjection_eq_self
          problem.feasibleSet
          ⟨xStar, hxStar⟩
          problem.isComplete_feasibleSet
          problem.convex_feasibleSet
          hxStar
    · exact
        (projection_fixed_iff_nonnegative_pairing problem xStar hxStar
          (gradient problem.objective xStar) hα_pos).2 hpair
  · rintro ⟨δBar, hδBar, hprojection⟩
    have hfixed :
        nearestPointProjection
            problem.feasibleSet
            ⟨xStar, hxStar⟩
            problem.isComplete_feasibleSet
            problem.convex_feasibleSet
            (xStar - δBar • gradient problem.objective xStar) = xStar :=
      hprojection δBar ⟨le_of_lt hδBar, le_rfl⟩
    have hpair :
        ∀ x : EuclideanSpace ℝ (Fin n), x ∈ problem.feasibleSet → 0 ≤ inner ℝ (x - xStar) (gradient problem.objective xStar) :=
      (projection_fixed_iff_nonnegative_pairing problem xStar hxStar
        (gradient problem.objective xStar) hδBar).1 hfixed
    have hmultiplier' :
        ∃ multiplier : EuclideanSpace ℝ (Fin m),
          gradient problem.objective xStar =
            Matrix.toEuclideanLin problem.constraintMatrix multiplier :=
      (exists_multiplier_iff_nonnegative_pairing problem xStar hxStar
        (gradient problem.objective xStar)).2 hpair
    rcases hmultiplier' with ⟨multiplier, hmultiplier⟩
    refine ⟨multiplier, ?_⟩
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      congrArg WithLp.ofLp hmultiplier

end LinearEqualityConstrainedProblem
