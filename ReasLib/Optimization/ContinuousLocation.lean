/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import ReasLib.Analysis.Convex.RegularizedMax
public import ReasLib.Analysis.SpecialFunctions.Huber
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import ReasLib.Analysis.Convex.Conjugate.Huber
public import ReasLib.Analysis.Normed.Operator.Bilinear
public import ReasLib.Analysis.InnerProductSpace.Convex
import ReasLib.Analysis.InnerProductSpace.Quadratic
import ReasLib.Analysis.Normed.Lp.Dual
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Continuous location and smoothing

The continuous location objective sums weighted distances to fixed centers and
is minimized over a ball. The dual representation uses a tuple of unit balls
and a population-weighted quadratic prox function. The smoothed maximum separates
into weighted one-sided Huber losses, evaluated at Euclidean distances in the
inner-product setting and at ℓ¹ distances in the coordinate sup-norm setting.

The prox suprema and the weighted coupling bound specialize a smoothing gap
estimate to objective and population-normalized bounds proportional to `1 / (N + 1)`.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004),
  Chapter 6.
* Yurii Nesterov, *Smooth Minimization of Non-Smooth Functions*, Section 4.
-/

@[expose] public noncomputable section

open scoped BigOperators

universe u v

variable {ι : Type u}

/-- The positive population weights `m_j` used in the continuous location model. -/
abbrev ContinuousLocationWeights (ι : Type u) :=
  ι → {m : ℝ // 0 < m}

namespace ContinuousLocationWeights

/-- Every population weight is strictly positive. -/
@[simp] theorem weights_pos (weights : ContinuousLocationWeights ι) (j : ι) :
    0 < (weights j : ℝ) :=
  (weights j).2

end ContinuousLocationWeights

section

variable [Fintype ι]
variable (E : Type v) [NormedAddCommGroup E]

/-- The dual feasible set `Q₂`, consisting of tuples whose components all have norm at most `1`. -/
def continuousLocationDualAdmissibleSet : Set (ι → E) :=
  {u | ∀ j, ‖u j‖ ≤ 1}

/-- The weighted Euclidean norm on dual tuples used in the prox-function `d₂`, given by the
square root of the sum of population-weighted squared component norms. -/
def continuousLocationDualTupleNorm
    (weights : ContinuousLocationWeights ι) (u : ι → E) : ℝ :=
  Real.sqrt (∑ j, (weights j : ℝ) * ‖u j‖ ^ (2 : ℕ))

/-- The prox-function `d₂(u) = (1 / 2) \sum_j m_j \|u_j\|^2`, written via the weighted
tuple norm. -/
def continuousLocationDualProxFunction
    (weights : ContinuousLocationWeights ι) : (ι → E) → ℝ :=
  fun u ↦ (1 / 2 : ℝ) * (continuousLocationDualTupleNorm E weights u) ^ (2 : ℕ)

end

section

variable [Fintype ι]

/-- The total population weight `P = \sum_j m_j` in the continuous location model. -/
def continuousLocationTotalPopulation (weights : ContinuousLocationWeights ι) : ℝ :=
  ∑ j, (weights j : ℝ)

end

variable [Fintype ι]

/-- Expanding `continuousLocationTotalPopulation` gives the finite sum `\sum_j m_j`. -/
theorem continuousLocationTotalPopulation_def
    (weights : ContinuousLocationWeights ι) :
    continuousLocationTotalPopulation weights = ∑ j, (weights j : ℝ) :=
  rfl

section

variable (E : Type v) [NormedAddCommGroup E]

/-- The quantity `D₂`, defined as the supremum of the prox-function `d₂` on the dual
feasible set `Q₂`. -/
def ContinuousLocation.dualProxSup (weights : ContinuousLocationWeights ι) : ℝ :=
  sSup (continuousLocationDualProxFunction E weights '' continuousLocationDualAdmissibleSet E)

end

section

variable (E : Type v) [NormedAddCommGroup E]

/-- Expanding `ContinuousLocation.dualProxSup` gives the supremum of `d₂` over `Q₂`. -/
theorem ContinuousLocation.dualProxSup_def
    (weights : ContinuousLocationWeights ι) :
    ContinuousLocation.dualProxSup E weights =
      sSup
        (continuousLocationDualProxFunction E weights ''
          continuousLocationDualAdmissibleSet E) :=
  rfl

/-- The dual prox-function is the weighted quadratic `\frac12 \sum_j m_j \|u_j\|^2`. -/
lemma continuousLocationDualProxFunction_eq_half_weighted_sum_sq_norm
    (weights : ContinuousLocationWeights ι) (u : ι → E) :
    continuousLocationDualProxFunction E weights u =
      (1 / 2 : ℝ) * ∑ j, (weights j : ℝ) * ‖u j‖ ^ (2 : ℕ) := by
  -- Squaring the tuple norm removes the outer square root because each summand is nonnegative.
  have hnonneg : 0 ≤ ∑ j, (weights j : ℝ) * ‖u j‖ ^ (2 : ℕ) := by
    refine Finset.sum_nonneg ?_
    intro j _
    exact mul_nonneg (le_of_lt (ContinuousLocationWeights.weights_pos weights j))
      (sq_nonneg ‖u j‖)
  rw [continuousLocationDualProxFunction, continuousLocationDualTupleNorm, Real.sq_sqrt hnonneg]

/-- Every dual feasible tuple has prox-value at most half the total population weight. -/
lemma ContinuousLocation.dualProx_le_half_totalPopulation_of_mem
    (weights : ContinuousLocationWeights ι) {u : ι → E}
    (hu : u ∈ continuousLocationDualAdmissibleSet E) :
    continuousLocationDualProxFunction E weights u ≤
      continuousLocationTotalPopulation weights / 2 := by
  -- Each feasibility constraint `‖u_j‖ ≤ 1` upgrades to `‖u_j‖^2 ≤ 1`.
  have hsquare_le_one : ∀ j, ‖u j‖ ^ (2 : ℕ) ≤ 1 := by
    intro j
    nlinarith [norm_nonneg (u j), hu j]
  have hsum_le :
      ∑ j, (weights j : ℝ) * ‖u j‖ ^ (2 : ℕ) ≤
        ∑ j, (weights j : ℝ) := by
    -- Summing the coordinatewise inequalities gives the global quadratic bound.
    refine Finset.sum_le_sum ?_
    intro j _
    calc
      (weights j : ℝ) * ‖u j‖ ^ (2 : ℕ) ≤ (weights j : ℝ) * 1 := by
        exact mul_le_mul_of_nonneg_left (hsquare_le_one j)
          (le_of_lt (ContinuousLocationWeights.weights_pos weights j))
      _ = (weights j : ℝ) := by simp
  -- Rewrite the prox-function and compare it to the total population sum.
  rw [continuousLocationDualProxFunction_eq_half_weighted_sum_sq_norm]
  simpa [continuousLocationTotalPopulation_def, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    using
      (mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ (1 / 2 : ℝ) by norm_num))

/-- A tuple whose components all have unit norm has prox-value equal to half the total
population weight. -/
lemma ContinuousLocation.dualProx_eq_half_totalPopulation_of_forall_norm_eq_one
    (weights : ContinuousLocationWeights ι) {u : ι → E}
    (hu : ∀ j, ‖u j‖ = 1) :
    continuousLocationDualProxFunction E weights u =
      continuousLocationTotalPopulation weights / 2 := by
  -- Unit norms force each quadratic term to collapse to its weight.
  rw [continuousLocationDualProxFunction_eq_half_weighted_sum_sq_norm]
  have hsum_eq :
      ∑ j, (weights j : ℝ) * ‖u j‖ ^ (2 : ℕ) =
        ∑ j, (weights j : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro j _
    simp [hu j]
  rw [hsum_eq]
  simp [continuousLocationTotalPopulation_def, div_eq_mul_inv, mul_comm]

-- Proof sketch: in a nontrivial real normed space, choose for each block `u_j` a unit vector;
-- then every component saturates the constraint `‖u_j‖ ≤ 1`, so `d₂(u) = (1 / 2) * ∑_j m_j`.
-- The reverse inequality follows because each admissible block has norm at most `1`, hence
-- `‖u_j‖^2 ≤ 1` in the weighted sum defining `d₂`.
/-- In a nontrivial real normed space, the supremum
`D₂` of the prox-function `d₂` on `Q₂` equals `P / 2`, where `P = \sum_j m_j` is the total
population weight of the model. -/
theorem ContinuousLocation.dualProxSup_eq_half_totalPopulation
    [NormedSpace ℝ E] [Nontrivial E] (weights : ContinuousLocationWeights ι) :
    ContinuousLocation.dualProxSup E weights = continuousLocationTotalPopulation weights / 2 :=
by
  let s : Set ℝ :=
    continuousLocationDualProxFunction E weights '' continuousLocationDualAdmissibleSet E
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let e : E := (‖x‖⁻¹ : ℝ) • x
  let uStar : ι → E := fun _ ↦ e
  have huStar_norm : ∀ j, ‖uStar j‖ = 1 := by
    -- The normalized nonzero vector gives a unit vector in every coordinate.
    intro j
    simpa [uStar, e] using (norm_smul_inv_norm (𝕜 := ℝ) (x := x) hx)
  have huStar_mem : uStar ∈ continuousLocationDualAdmissibleSet E := by
    -- The constant unit tuple lies in the coordinatewise unit ball.
    intro j
    rw [huStar_norm j]
  have huStar_value :
      continuousLocationDualProxFunction E weights uStar =
        continuousLocationTotalPopulation weights / 2 := by
    -- Saturating every coordinate makes the prox-function hit the target value.
    exact ContinuousLocation.dualProx_eq_half_totalPopulation_of_forall_norm_eq_one
      E weights huStar_norm
  have huStar_image : continuousLocationDualProxFunction E weights uStar ∈ s := by
    exact ⟨uStar, huStar_mem, rfl⟩
  have hUpper : ∀ y ∈ s, y ≤ continuousLocationTotalPopulation weights / 2 := by
    -- Every image point comes from an admissible tuple, so the universal upper bound applies.
    intro y hy
    rcases hy with ⟨u, hu, rfl⟩
    exact ContinuousLocation.dualProx_le_half_totalPopulation_of_mem E weights hu
  have hBdd : BddAbove s := by
    exact ⟨continuousLocationTotalPopulation weights / 2, hUpper⟩
  have hsSup :
      sSup s = continuousLocationTotalPopulation weights / 2 := by
    refine le_antisymm ?_ ?_
    · -- The supremum is bounded above by the common admissible upper bound.
      exact csSup_le ⟨_, huStar_image⟩ hUpper
    · -- The explicit unit tuple shows the upper bound is attained inside the image.
      exact le_csSup_of_le hBdd huStar_image (le_of_eq huStar_value.symm)
  simpa [ContinuousLocation.dualProxSup_def, s] using hsSup

end

end

public section

noncomputable section

open scoped BigOperators

universe u v

variable {ι : Type u}

section Geometry

variable {E : Type v} [NormedAddCommGroup E]

-- Proof sketch: unfold `continuousLocationDualAdmissibleSet`; membership is exactly the defining
-- coordinatewise unit-ball condition on the tuple `u`.
/-- A tuple belongs to `Q₂` exactly when each coordinate has norm at most `1`. -/
theorem mem_continuousLocationDualAdmissibleSet_iff (u : ι → E) :
    u ∈ continuousLocationDualAdmissibleSet E ↔ ∀ j, ‖u j‖ ≤ 1 :=
by
  -- The owner is definitionally the coordinatewise unit ball.
  rfl

variable [Fintype ι]

-- Proof sketch: unfold `continuousLocationDualTupleNorm`.
/-- Evaluating the weighted dual tuple norm expands to the formula
`(∑_j m_j ‖u_j‖²)^(1/2)`. -/
theorem continuousLocationDualTupleNorm_def
    (weights : ContinuousLocationWeights ι) (u : ι → E) :
    continuousLocationDualTupleNorm E weights u =
      Real.sqrt (∑ j, (weights j : ℝ) * ‖u j‖ ^ (2 : ℕ)) :=
by
  -- The tuple norm already uses the displayed weighted square-sum formula.
  rfl

-- Proof sketch: unfold `continuousLocationDualProxFunction`; the right-hand side is exactly the
-- defining quadratic expression in `continuousLocationDualTupleNorm`.
/-- Expanding `continuousLocationDualProxFunction` recovers the quadratic formula
`d₂(u) = (1 / 2) ‖u‖²`. -/
theorem continuousLocationDualProxFunction_def
    (weights : ContinuousLocationWeights ι) (u : ι → E) :
    continuousLocationDualProxFunction E weights u =
      (1 / 2 : ℝ) * (continuousLocationDualTupleNorm E weights u) ^ (2 : ℕ) :=
by
  -- The prox-function is defined by the quadratic expression in the tuple norm.
  rfl

end Geometry

section Smoothing

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The `j`-th coordinate contribution to the continuous-location smoothing operator. -/
private def continuousLocationCoordinateMap (E : Type v) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (j : ι) :
    E →L[ℝ] StrongDual ℝ (ι → E) :=
  (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.proj j : (ι → E) →L[ℝ] E)).comp
    (innerSL ℝ)

/-- The `j`-th coordinate contribution evaluates to the pairing `u ↦ ⟪u_j, x⟫`. -/
-- Proof sketch: unfold `continuousLocationCoordinateMap`; evaluation reduces to the `j`-th
-- projection followed by the real inner-product functional.
private theorem continuousLocationCoordinateMap_apply
    (j : ι) (x : E) (u : ι → E) :
    continuousLocationCoordinateMap E j x u = inner ℝ (u j) x :=
by
  -- Unfold the coordinate map and evaluate the projection followed by `innerSL`.
  simp [continuousLocationCoordinateMap, real_inner_comm]

variable [Fintype ι]

/-- The continuous-location specialization of the generic smoothing operator
`x ↦ (u ↦ ∑_j m_j ⟪u_j, x⟫)`. -/
def continuousLocationSmoothingMap (E : Type v) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (weights : ContinuousLocationWeights ι) :
    E →L[ℝ] StrongDual ℝ (ι → E) :=
  ∑ j, (weights j : ℝ) • continuousLocationCoordinateMap E j

-- Proof sketch: expand the finite weighted sum of the coordinate dual functionals.
/-- The continuous-location smoothing operator acts by the weighted pairing
`u ↦ ∑_j m_j ⟪u_j, x⟫`. -/
theorem continuousLocationSmoothingMap_apply
    (weights : ContinuousLocationWeights ι) (x : E) (u : ι → E) :
    continuousLocationSmoothingMap E weights x u =
      ∑ j, (weights j : ℝ) * inner ℝ (u j) x :=
by
  -- Evaluate the finite weighted sum of coordinate functionals coordinatewise.
  simp [continuousLocationSmoothingMap, continuousLocationCoordinateMap_apply]

namespace ContinuousLocation

/-- The weighted center-evaluation term
`u ↦ ∑_j m_j ⟪u_j, c_j⟫` appearing in the continuous-location specialization. -/
@[expose] def centerPenalty
    (weights : ContinuousLocationWeights ι) (centers : ι → E) : (ι → E) → ℝ :=
  fun u ↦ ∑ j, (weights j : ℝ) * inner ℝ (u j) (centers j)

-- Proof sketch: unfold the generic owner, evaluate `continuousLocationSmoothingMap`, and combine
-- the two weighted pairing sums into the pairing with `x - c_j`.
/-- Evaluating the regularized maximand in the continuous-location specialization recovers the
displayed weighted-pairing formula `u ↦ ∑_j m_j ⟪u_j, x - c_j⟫ - μ d₂(u)`. -/
theorem maximand_apply
    (weights : ContinuousLocationWeights ι) (centers : ι → E)
    (μ : {μ : ℝ // 0 < μ}) (x : E) (u : ι → E) :
    smoothedPrimalObjectiveMaximand
        (continuousLocationSmoothingMap E weights)
        (centerPenalty weights centers)
        (continuousLocationDualProxFunction E weights)
        (μ : ℝ) x u =
      (∑ j, (weights j : ℝ) * inner ℝ (u j) (x - centers j)) -
        (μ : ℝ) * continuousLocationDualProxFunction E weights u :=
by
  -- Expand the owner maximand into the smoothing term, center term, and prox penalty.
  calc
    smoothedPrimalObjectiveMaximand
        (continuousLocationSmoothingMap E weights)
        (centerPenalty weights centers)
        (continuousLocationDualProxFunction E weights)
        (μ : ℝ) x u =
      (∑ j, (weights j : ℝ) * inner ℝ (u j) x) -
        (∑ j, (weights j : ℝ) * inner ℝ (u j) (centers j)) -
        (μ : ℝ) * continuousLocationDualProxFunction E weights u := by
          simp [smoothedPrimalObjectiveMaximand, continuousLocationSmoothingMap_apply,
            centerPenalty]
    _ =
      (∑ j, (weights j : ℝ) * inner ℝ (u j) (x - centers j)) -
        (μ : ℝ) * continuousLocationDualProxFunction E weights u := by
          have hsum :
              ∑ j, (weights j : ℝ) * inner ℝ (u j) (x - centers j) =
                ∑ j, (weights j : ℝ) * inner ℝ (u j) x -
                  ∑ j, (weights j : ℝ) * inner ℝ (u j) (centers j) := by
            calc
              ∑ j, (weights j : ℝ) * inner ℝ (u j) (x - centers j)
                  = ∑ j, ((weights j : ℝ) * inner ℝ (u j) x -
                      (weights j : ℝ) * inner ℝ (u j) (centers j)) := by
                        refine Finset.sum_congr rfl ?_
                        intro j hj
                        rw [inner_sub_right]
                        ring
              _ = ∑ j, (weights j : ℝ) * inner ℝ (u j) x -
                    ∑ j, (weights j : ℝ) * inner ℝ (u j) (centers j) := by
                      rw [Finset.sum_sub_distrib]
          rw [← hsum]

/-- The smooth approximation `f_μ` of the continuous-location objective is the regularized
dual supremum with zero primal offset, feasible set `Q₂`, weighted quadratic prox-function
`d₂(u) = (1 / 2) ‖u‖²`, and center term `u ↦ ∑_j m_j ⟪u_j, c_j⟫`. -/
abbrev smoothApproximation
    (weights : ContinuousLocationWeights ι) (centers : ι → E)
    (μ : {μ : ℝ // 0 < μ}) : E → ℝ :=
  smoothedPrimalObjective
    (continuousLocationSmoothingMap E weights)
    (continuousLocationDualAdmissibleSet E)
    0
    (centerPenalty weights centers)
    (continuousLocationDualProxFunction E weights)
    (μ : ℝ)

-- Proof sketch: apply `smoothedPrimalObjective_apply` to the continuous-location specialization of
-- the generic smoothing owner.
/-- Evaluating the smooth approximation recovers the defining supremum over the dual set `Q₂`. -/
theorem smoothApproximation_apply
    (weights : ContinuousLocationWeights ι) (centers : ι → E)
    (μ : {μ : ℝ // 0 < μ}) (x : E) :
    smoothApproximation weights centers μ x =
      sSup
        (smoothedPrimalObjectiveMaximand
            (continuousLocationSmoothingMap E weights)
            (centerPenalty weights centers)
            (continuousLocationDualProxFunction E weights)
            (μ : ℝ) x ''
          continuousLocationDualAdmissibleSet E) :=
by
  -- The continuous-location objective has zero primal offset.
  rw [smoothApproximation, smoothedPrimalObjective_apply]
  simp

/-- The continuous-location maximand separates into a weighted sum of inner-product pairings
with the centered vectors minus their coordinatewise quadratic penalties. -/
private theorem maximand_eq_coordinateSum
    (weights : ContinuousLocationWeights ι) (centers : ι → E)
    (μ : {μ : ℝ // 0 < μ}) (x : E) (u : ι → E) :
    smoothedPrimalObjectiveMaximand
        (continuousLocationSmoothingMap E weights)
        (centerPenalty weights centers)
        (continuousLocationDualProxFunction E weights)
        (μ : ℝ) x u =
      ∑ j, (weights j : ℝ) *
        (inner ℝ (u j) (x - centers j) - ((μ : ℝ) / 2) * ‖u j‖ ^ (2 : ℕ)) := by
  -- Rewrite the owner maximand and distribute the scalar prox penalty across the sum.
  rw [maximand_apply,
    continuousLocationDualProxFunction_eq_half_weighted_sum_sq_norm]
  have hpenalty :
      (μ : ℝ) * ((1 / 2 : ℝ) * ∑ j, (weights j : ℝ) * ‖u j‖ ^ (2 : ℕ)) =
        ∑ j, (μ : ℝ) * ((1 / 2 : ℝ) * ((weights j : ℝ) * ‖u j‖ ^ (2 : ℕ))) := by
    calc
      (μ : ℝ) * ((1 / 2 : ℝ) * ∑ j, (weights j : ℝ) * ‖u j‖ ^ (2 : ℕ))
          = (((μ : ℝ) * (1 / 2 : ℝ)) * ∑ j, (weights j : ℝ) * ‖u j‖ ^ (2 : ℕ)) := by
              ring
      _ = ∑ j, (((μ : ℝ) * (1 / 2 : ℝ)) * ((weights j : ℝ) * ‖u j‖ ^ (2 : ℕ))) := by
            rw [Finset.mul_sum]
      _ = ∑ j, (μ : ℝ) * ((1 / 2 : ℝ) * ((weights j : ℝ) * ‖u j‖ ^ (2 : ℕ))) := by
            refine Finset.sum_congr rfl ?_
            intro j hj
            ring
  rw [hpenalty]
  calc
    ∑ j, (weights j : ℝ) * inner ℝ (u j) (x - centers j) -
        ∑ j, (μ : ℝ) * ((1 / 2 : ℝ) * ((weights j : ℝ) * ‖u j‖ ^ (2 : ℕ))) =
      ∑ j, ((weights j : ℝ) * inner ℝ (u j) (x - centers j) -
        (μ : ℝ) * ((1 / 2 : ℝ) * ((weights j : ℝ) * ‖u j‖ ^ (2 : ℕ)))) := by
          rw [Finset.sum_sub_distrib]
    _ = ∑ j, (weights j : ℝ) *
        (inner ℝ (u j) (x - centers j) - ((μ : ℝ) / 2) * ‖u j‖ ^ (2 : ℕ)) := by
          refine Finset.sum_congr rfl ?_
          intro j hj
          ring

omit [InnerProductSpace ℝ E] in
/-- At the norm of a vector, the one-sided and radial Huber penalties agree. -/
private theorem huberRadial_eq_huberOneSided_norm
    (μ : {μ : ℝ // 0 < μ}) (z : E) :
    huberRadial (μ : ℝ) z = huberOneSided μ ‖z‖ := by
  rw [huberRadial_apply, huberOneSided_eq_piecewise μ (norm_nonneg z)]

/-- Every vector in the unit ball gives a penalized pairing bounded by the one-sided Huber
loss at the norm of the paired vector. -/
private theorem coordinateContribution_le_huberLoss
    (μ : {μ : ℝ // 0 < μ}) (z u : E) (hu : ‖u‖ ≤ 1) :
    inner ℝ u z - ((μ : ℝ) / 2) * ‖u‖ ^ (2 : ℕ) ≤ huberOneSided μ ‖z‖ := by
  rw [← huberRadial_eq_huberOneSided_norm, real_inner_comm z u]
  exact (ConvexAnalysis.isGreatest_huberRadial_closedUnitBall (μ : ℝ) μ.2 z).2
    ⟨u, mem_closedBall_zero_iff.mpr hu, rfl⟩

/-- Some vector in the unit ball attains the one-sided Huber loss at the norm of the paired
vector. -/
private theorem coordinateContribution_exists_eq_huberLoss
    (μ : {μ : ℝ // 0 < μ}) (z : E) :
    ∃ u : E, ‖u‖ ≤ 1 ∧
      inner ℝ u z - ((μ : ℝ) / 2) * ‖u‖ ^ (2 : ℕ) = huberOneSided μ ‖z‖ := by
  obtain ⟨u, hu, hvalue⟩ :=
    (ConvexAnalysis.isGreatest_huberRadial_closedUnitBall (μ : ℝ) μ.2 z).1
  refine ⟨u, mem_closedBall_zero_iff.mp hu, ?_⟩
  rw [real_inner_comm z u, ← huberRadial_eq_huberOneSided_norm]
  exact hvalue

-- Proof sketch: separate the dual maximization into the independent coordinate problems indexed
-- by `j`, identify each scalar maximization with `huberOneSided μ ‖x - c_j‖`, and
-- sum the resulting contributions with the weights `m_j`.
/-- The continuous-location smooth approximation is the population-weighted sum of one-sided
Huber losses at the distances `‖x - c_j‖` to the centers. -/
theorem smoothApproximation_eq_sum_huberOneSided
    (weights : ContinuousLocationWeights ι) (centers : ι → E)
    (μ : {μ : ℝ // 0 < μ}) (x : E) :
    smoothApproximation weights centers μ x =
      ∑ j, (weights j : ℝ) * huberOneSided μ ‖x - centers j‖ :=
by
  classical
  let s : Set ℝ :=
    smoothedPrimalObjectiveMaximand
        (continuousLocationSmoothingMap E weights)
        (centerPenalty weights centers)
        (continuousLocationDualProxFunction E weights)
        (μ : ℝ) x '' continuousLocationDualAdmissibleSet E
  rw [smoothApproximation_apply]
  change sSup s = ∑ j, (weights j : ℝ) * huberOneSided μ ‖x - centers j‖
  have hs_nonempty : s.Nonempty := by
    -- The zero tuple is always feasible, so the image set is nonempty.
    let u0 : ι → E := fun _ ↦ 0
    refine ⟨smoothedPrimalObjectiveMaximand
      (continuousLocationSmoothingMap E weights)
      (centerPenalty weights centers)
      (continuousLocationDualProxFunction E weights)
      (μ : ℝ) x u0, ?_⟩
    refine ⟨u0, ?_, rfl⟩
    intro j
    simp [u0]
  have hs_upper :
      ∀ y ∈ s, y ≤ ∑ j, (weights j : ℝ) * huberOneSided μ ‖x - centers j‖ := by
    intro y hy
    rcases hy with ⟨u, hu, rfl⟩
    have hu_norm : ∀ j, ‖u j‖ ≤ 1 := (mem_continuousLocationDualAdmissibleSet_iff u).1 hu
    -- The objective separates by coordinates, and each coordinate is bounded by its Huber value.
    rw [maximand_eq_coordinateSum]
    refine Finset.sum_le_sum ?_
    intro j hj
    exact mul_le_mul_of_nonneg_left
      (coordinateContribution_le_huberLoss μ (x - centers j) (u j) (hu_norm j))
      (le_of_lt (ContinuousLocationWeights.weights_pos weights j))
  have hs_bdd : BddAbove s := ⟨_, hs_upper⟩
  choose uStar huStar_norm huStar_value using
    fun j : ι ↦ coordinateContribution_exists_eq_huberLoss
      μ (x - centers j)
  have huStar_mem : uStar ∈ continuousLocationDualAdmissibleSet E := by
    -- The chosen coordinate witnesses are feasible in every coordinate.
    exact (mem_continuousLocationDualAdmissibleSet_iff uStar).2 huStar_norm
  have huStar_image :
      smoothedPrimalObjectiveMaximand
          (continuousLocationSmoothingMap E weights)
          (centerPenalty weights centers)
          (continuousLocationDualProxFunction E weights)
          (μ : ℝ) x uStar ∈ s := by
    exact ⟨uStar, huStar_mem, rfl⟩
  have huStar_eq :
      smoothedPrimalObjectiveMaximand
          (continuousLocationSmoothingMap E weights)
          (centerPenalty weights centers)
          (continuousLocationDualProxFunction E weights)
          (μ : ℝ) x uStar =
        ∑ j, (weights j : ℝ) * huberOneSided μ ‖x - centers j‖ := by
    -- The chosen witnesses attain the scalar Huber value in every coordinate.
    rw [maximand_eq_coordinateSum]
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [huStar_value j]
  refine le_antisymm ?_ ?_
  · exact csSup_le hs_nonempty hs_upper
  · exact le_csSup_of_le hs_bdd huStar_image (le_of_eq huStar_eq.symm)

end ContinuousLocation

end Smoothing

namespace ContinuousLocation

/-- The infimum of the weighted sum of distances to the centers over the ball
`‖x‖ ≤ rbar`. -/
@[expose] def optimalValue {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (m : ι → ℝ) (c : ι → E) (rbar : ℝ) : ℝ :=
  let f : E → ℝ := fun x => ∑ j, m j * ‖x - c j‖
  sInf (f '' {x : E | ‖x‖ ≤ rbar})

/-- The optimal value is the infimum of the weighted distance objective on the centered ball. -/
theorem optimalValue_def {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (m : ι → ℝ) (c : ι → E) (rbar : ℝ) :
    optimalValue m c rbar = sInf ((fun x => ∑ j, m j * ‖x - c j‖) '' {x | ‖x‖ ≤ rbar}) :=
  rfl

/-- The supremum of the primal prox-function `(1/2)‖x‖²` on the centered ball
of nonnegative radius `rbar` is `(1/2)rbar²`. -/
theorem primalProxSup_eq_half_radius_sq (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (rbar : ℝ) (hrbar : 0 ≤ rbar) :
    let Q1 : Set E := {x | ‖x‖ ≤ rbar}
    let d1 : E → ℝ := fun x => (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ)
    sSup (d1 '' Q1) = (1 / 2 : ℝ) * rbar ^ (2 : ℕ) := by
  intro Q1 d1
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let e : E := (‖x‖⁻¹ : ℝ) • x
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
  let x0 : E := rbar • e
  have hx0 : ‖x0‖ = rbar := by
    simp [x0, norm_smul, he, Real.norm_eq_abs, abs_of_nonneg hrbar]
  have hmem : (1 / 2 : ℝ) * rbar ^ 2 ∈ d1 '' Q1 := by
    exact ⟨x0, hx0.le, by simp [d1, hx0]⟩
  have hupper : ∀ y ∈ d1 '' Q1, y ≤ (1 / 2 : ℝ) * rbar ^ 2 := by
    rintro y ⟨z, hz, rfl⟩
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (by norm_num)
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hupper) (le_csSup ⟨_, hupper⟩ hmem)

/-- Under nonnegative weights, the prox-term `d2(u) = (1/2) * (sqrt (∑ m_j ‖u_j‖^2))^2` simplifies
to the weighted sum `d2(u) = (1/2) * ∑ m_j ‖u_j‖^2`. -/
lemma dualProx_eq_half_sum_sq_norm {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (m : ι → ℝ) (hm : ∀ j, 0 ≤ m j)
    (u : ι → E) :
    (1 / 2 : ℝ) *
        (Real.sqrt (∑ j, m j * ‖u j‖ ^ (2 : ℕ))) ^ (2 : ℕ) =
      (1 / 2 : ℝ) * ∑ j, m j * ‖u j‖ ^ (2 : ℕ) := by
  set S : ℝ := ∑ j, m j * ‖u j‖ ^ (2 : ℕ)
  have hS_nonneg : 0 ≤ S := by
    refine Finset.sum_nonneg ?_
    intro j hj
    exact mul_nonneg (hm j) (pow_nonneg (norm_nonneg _) _)
  have hsqrt : (Real.sqrt S) ^ (2 : ℕ) = S := by
    simpa using (Real.sq_sqrt hS_nonneg)
  simp [S, hsqrt]

/-- For nonnegative weights, the supremum of the weighted quadratic dual prox-function
on the product of the closed unit balls is half the sum of the weights. -/
theorem dualProxSup_eq_half_sum {ι : Type*} [Fintype ι] (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (m : ι → ℝ) (hm : ∀ j, 0 ≤ m j) :
    let d2 : (ι → E) → ℝ := fun u =>
      (1 / 2 : ℝ) * (Real.sqrt (∑ j, m j * ‖u j‖ ^ (2 : ℕ))) ^ (2 : ℕ)
    sSup (d2 '' continuousLocationDualAdmissibleSet E) = (1 / 2 : ℝ) * ∑ j, m j := by
  intro d2
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let u0 : ι → E := fun _ => (‖x‖⁻¹ : ℝ) • x
  have hone (j : ι) : ‖u0 j‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
  have hmem : (1 / 2 : ℝ) * (∑ j, m j) ∈ d2 '' continuousLocationDualAdmissibleSet E := by
    refine ⟨u0, fun j => (hone j).le, ?_⟩
    change (1 / 2 : ℝ) * (Real.sqrt (∑ j, m j * ‖u0 j‖ ^ 2)) ^ 2 = _
    rw [dualProx_eq_half_sum_sq_norm m hm u0]
    simp [hone]
  have hupper : ∀ y ∈ d2 '' continuousLocationDualAdmissibleSet E,
      y ≤ (1 / 2 : ℝ) * ∑ j, m j := by
    rintro y ⟨u, hu, rfl⟩
    change (1 / 2 : ℝ) * (Real.sqrt (∑ j, m j * ‖u j‖ ^ 2)) ^ 2 ≤ _
    rw [dualProx_eq_half_sum_sq_norm m hm u]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ?_) (by norm_num)
    simpa using mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hu j) 2) (hm j)
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hupper) (le_csSup ⟨_, hupper⟩ hmem)

/-- With coupling constant `√P` and prox suprema `rbar²/2` and `P/2`, the gap factor
simplifies to `2 P rbar / (N+1)`. -/
private lemma rate_sqrt_simplify (P rbar : ℝ) (hP : 0 ≤ P) (hrbar : 0 ≤ rbar) (N : ℕ) :
    (4 * Real.sqrt P) / ((N : ℝ) + 1) *
        Real.sqrt (((1 / 2 : ℝ) * rbar ^ (2 : ℕ)) * ((1 / 2 : ℝ) * P)) =
      (2 * P * rbar) / ((N : ℝ) + 1) := by
  have hden : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hden' : (N : ℝ) + 1 ≠ 0 := ne_of_gt hden
  have hsqrt :
      Real.sqrt (((1 / 2 : ℝ) * rbar ^ (2 : ℕ)) * ((1 / 2 : ℝ) * P)) =
        (rbar * Real.sqrt P) / 2 := by
    have hrbar2 : 0 ≤ rbar ^ (2 : ℕ) := by positivity
    calc
      Real.sqrt (((1 / 2 : ℝ) * rbar ^ (2 : ℕ)) * ((1 / 2 : ℝ) * P)) =
          Real.sqrt (P * (rbar ^ (2 : ℕ) / 4)) := by
            congr 1
            ring
      _ = Real.sqrt P * Real.sqrt (rbar ^ (2 : ℕ) / 4) := by
          simpa [mul_assoc] using (Real.sqrt_mul hP (rbar ^ (2 : ℕ) / 4))
      _ = Real.sqrt P * (rbar / 2) := by
          have hsqrt_quarter : Real.sqrt (1 / 4 : ℝ) = (1 / 2 : ℝ) := by
            rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num,
              Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
          have hsqrt_rbar : Real.sqrt (rbar ^ (2 : ℕ)) = rbar := by
            -- `rbar ^ 2 = rbar * rbar` and `sqrt (x*x) = x` for `x ≥ 0`
            simpa [pow_two] using (Real.sqrt_mul_self hrbar)
          have hsqrt_div4 : Real.sqrt (rbar ^ (2 : ℕ) / 4) = rbar / 2 := by
            have hmul :
                Real.sqrt (rbar ^ (2 : ℕ) / 4) =
                  Real.sqrt (rbar ^ (2 : ℕ)) * Real.sqrt (1 / 4 : ℝ) := by
              simp [div_eq_mul_inv]
            calc
              Real.sqrt (rbar ^ (2 : ℕ) / 4) =
                  Real.sqrt (rbar ^ (2 : ℕ)) *
                    Real.sqrt (1 / 4 : ℝ) := by
                      exact hmul
              _ = rbar * (1 / 2 : ℝ) := by
                  rw [hsqrt_rbar, hsqrt_quarter]
              _ = rbar / 2 := by ring
          simp [hsqrt_div4]
      _ = (rbar * Real.sqrt P) / 2 := by ring
  calc
    (4 * Real.sqrt P) / ((N : ℝ) + 1) *
        Real.sqrt (((1 / 2 : ℝ) * rbar ^ (2 : ℕ)) * ((1 / 2 : ℝ) * P)) =
        (4 * Real.sqrt P) / ((N : ℝ) + 1) * ((rbar * Real.sqrt P) / 2) := by
          rw [hsqrt]
    _ = (2 * P * rbar) / ((N : ℝ) + 1) := by
          field_simp [hden']
          have hmul : Real.sqrt P * Real.sqrt P = P := Real.mul_self_sqrt hP
          nlinarith [hmul]

/-- Convert an `f`-bound into the corresponding bound for the rescaled objective `ftilde`. -/
private lemma ftilde_bound_from_f_bound {P fval fstar rbar : ℝ} {N : ℕ} (hP : 0 ≤ P) (hrbar : 0 ≤ rbar)
    (h : fval - fstar ≤ (2 * P * rbar) / ((N : ℝ) + 1)) :
    (1 / P) * fval - (1 / P) * fstar ≤ (2 * rbar) / ((N : ℝ) + 1) := by
  by_cases hP0 : P = 0
  · subst hP0
    have : 0 ≤ (2 * rbar) / ((N : ℝ) + 1) := by positivity
    simpa using this
  · have hPpos : 0 < P := lt_of_le_of_ne hP (Ne.symm hP0)
    have hPinv_nonneg : 0 ≤ (1 / P) := by positivity
    have hR : (1 / P) * ((2 * P * rbar) / ((N : ℝ) + 1)) = (2 * rbar) / ((N : ℝ) + 1) := by
      have hnum : (1 / P) * (2 * P * rbar) = (2 * rbar) := by
        field_simp [hP0]
      calc
        (1 / P) * ((2 * P * rbar) / ((N : ℝ) + 1)) =
            ((1 / P) * (2 * P * rbar)) / ((N : ℝ) + 1) := by
              simp [mul_div_assoc]
        _ = (2 * rbar) / ((N : ℝ) + 1) := by
            rw [hnum]
    have hmul : (1 / P) * (fval - fstar) ≤ (1 / P) * ((2 * P * rbar) / ((N : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left h hPinv_nonneg
    have hL : (1 / P) * fval - (1 / P) * fstar = (1 / P) * (fval - fstar) := by ring
    calc
      (1 / P) * fval - (1 / P) * fstar = (1 / P) * (fval - fstar) := hL
      _ ≤ (1 / P) * ((2 * P * rbar) / ((N : ℝ) + 1)) := hmul
      _ = (2 * rbar) / ((N : ℝ) + 1) := hR

/-- For ordinary sup norms on the coordinate spaces, a smoothing gap estimate and a
unit-sphere pairing supremum of `√P` give prox suprema `rbar²/2` and `P/2` and rates
`2 P rbar / (N+1)` for the objective gap and `2 rbar / (N+1)` for the rescaled gap. -/
theorem supNormProxGapBound (p n : ℕ) (m : Fin p → ℝ)
    (c : Fin p → (Fin n → ℝ)) (rbar : ℝ)
    (A : (Fin n → ℝ) →L[ℝ] ((Fin p → (Fin n → ℝ)) →L[ℝ] ℝ)) (N : ℕ)
    (xhat : Fin n → ℝ) (hn : 0 < n) (hrbar : 0 ≤ rbar) (hm : ∀ j, 0 ≤ m j) :
    let Q1 : Set (Fin n → ℝ) := { x | ‖x‖ ≤ rbar }
    let d1 : (Fin n → ℝ) → ℝ := fun x => (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ)
    let Q2 : Set (Fin p → (Fin n → ℝ)) := { u | ∀ j, ‖u j‖ ≤ 1 }
    let norm2 : (Fin p → (Fin n → ℝ)) → ℝ :=
      fun u => Real.sqrt (∑ j, m j * ‖u j‖ ^ (2 : ℕ))
    let d2 : (Fin p → (Fin n → ℝ)) → ℝ := fun u => (1 / 2 : ℝ) * (norm2 u) ^ (2 : ℕ)
    let D1 : ℝ := sSup (d1 '' Q1)
    let D2 : ℝ := sSup (d2 '' Q2)
    let P : ℝ := ∑ j, m j
    let A' : (Fin n → ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin p → (Fin n → ℝ)) :=
      { toFun := fun x => (A x).toLinearMap
        map_add' := by
          intro x y
          ext u
          simp
        map_smul' := by
          intro r x
          ext u
          simp }
    let f : (Fin n → ℝ) → ℝ := fun x => ∑ j, m j * ‖x - c j‖
    let fstar : ℝ := optimalValue m c rbar
    let ftilde : (Fin n → ℝ) → ℝ := fun x => (1 / P) * f x
    let ftilde_star : ℝ := (1 / P) * fstar
    LinearMap.unitSpherePairingSup A' = Real.sqrt P →
      f xhat - fstar ≤ (4 * LinearMap.unitSpherePairingSup A') / ((N : ℝ) + 1) * Real.sqrt (D1 * D2) →
        D1 = (1 / 2 : ℝ) * rbar ^ (2 : ℕ) ∧
          D2 = (1 / 2 : ℝ) * P ∧
          f xhat - fstar ≤ (2 * P * rbar) / ((N : ℝ) + 1) ∧
          ftilde xhat - ftilde_star ≤ (2 * rbar) / ((N : ℝ) + 1) := by
  classical
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  dsimp
  intro hOp hgap
  have hD1 : sSup ((fun x : Fin (n + 1) → ℝ => (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ)) '' { x | ‖x‖ ≤ rbar }) =
      (1 / 2 : ℝ) * rbar ^ (2 : ℕ) :=
    primalProxSup_eq_half_radius_sq (Fin (n + 1) → ℝ) rbar hrbar
  have hD2 :
      sSup
          ((fun u : Fin p → Fin (n + 1) → ℝ =>
                (1 / 2 : ℝ) *
                  (Real.sqrt (∑ j, m j * ‖u j‖ ^ (2 : ℕ))) ^ (2 : ℕ)) '' { u | ∀ j, ‖u j‖ ≤ 1 }) =
        (1 / 2 : ℝ) * (∑ j, m j) :=
    dualProxSup_eq_half_sum (Fin (n + 1) → ℝ) m hm
  have hD1_simp :
      sSup ((fun x : Fin (n + 1) → ℝ => (2 : ℝ)⁻¹ * ‖x‖ ^ 2) '' { x | ‖x‖ ≤ rbar }) =
        (2 : ℝ)⁻¹ * rbar ^ 2 := by
    simpa [one_div] using hD1
  have hD2_simp :
      sSup
          ((fun u : Fin p → Fin (n + 1) → ℝ =>
                (2 : ℝ)⁻¹ *
                  (Real.sqrt (∑ j, m j * ‖u j‖ ^ 2)) ^ 2) '' { u | ∀ j, ‖u j‖ ≤ 1 }) =
        (2 : ℝ)⁻¹ * (∑ j, m j) := by
    simpa [one_div] using hD2
  have hP_nonneg : 0 ≤ (∑ j, m j) := by
    simpa using Finset.sum_nonneg (fun j _ => hm j)
  have hgap' :
      (∑ j, m j * ‖xhat - c j‖) - optimalValue m c rbar ≤
        (4 * Real.sqrt (∑ j, m j)) / ((N : ℝ) + 1) *
          Real.sqrt (((1 / 2 : ℝ) * rbar ^ (2 : ℕ)) * ((1 / 2 : ℝ) * (∑ j, m j))) := by
    simpa [hOp, hD1_simp, hD2_simp] using hgap
  have hfinal :
      (∑ j, m j * ‖xhat - c j‖) - optimalValue m c rbar ≤
        (2 * (∑ j, m j) * rbar) / ((N : ℝ) + 1) := by
    -- simplify the `sqrt` factor
    simpa using
      (le_trans hgap'
        (le_of_eq (rate_sqrt_simplify (P := ∑ j, m j) (rbar := rbar)
          hP_nonneg hrbar N)))
  refine ⟨hD1, ?_, hfinal, ?_⟩
  · simpa using hD2
  · -- divide by `P` to get the scaled bound
    have :=
      ftilde_bound_from_f_bound (P := ∑ j, m j)
        (fval := ∑ j, m j * ‖xhat - c j‖)
        (fstar := optimalValue m c rbar)
        (rbar := rbar) (N := N) hP_nonneg hrbar hfinal
    simpa using this

set_option maxHeartbeats 800000 in
/-- For the coordinatewise sup-norm dual balls and a quadratic prox penalty, the
smoothed maximum separates into population-weighted one-sided Huber losses at the
ℓ¹ coordinate distances. At nonnegative arguments the scalar loss is quadratic up
to `μ` and linear thereafter. -/
theorem supNormSmoothedMax_eq_sum_huber (p n : ℕ) (m : Fin p → ℝ)
    (c : Fin p → (Fin n → ℝ)) (μ : ℝ)
    (A : (Fin n → ℝ) →L[ℝ] ((Fin p → (Fin n → ℝ)) →L[ℝ] ℝ))
    (phihat : (Fin p → (Fin n → ℝ)) → ℝ) (hμ : 0 < μ) (hm : ∀ j, 0 ≤ m j)
    (hA :
      ∀ x u,
        A x u = ∑ j, m j * (∑ i, u j i * x i))
    (hphihat :
      ∀ u,
        phihat u = ∑ j, m j * (∑ i, u j i * c j i)) :
    let Q2 : Set (Fin p → (Fin n → ℝ)) := { u | ∀ j, ‖u j‖ ≤ 1 }
    let norm2 : (Fin p → (Fin n → ℝ)) → ℝ :=
      fun u => Real.sqrt (∑ j, m j * ‖u j‖ ^ (2 : ℕ))
    let d2 : (Fin p → (Fin n → ℝ)) → ℝ := fun u => (1 / 2 : ℝ) * (norm2 u) ^ (2 : ℕ)
    let fμ : (Fin n → ℝ) → ℝ := SmoothedMaxFunction Q2 A phihat d2 μ
    let ψμ : ℝ → ℝ :=
      fun τ =>
        sSup
          ((fun γ => γ * τ - (1 / 2 : ℝ) * μ * γ ^ (2 : ℕ)) '' (Set.Icc (0 : ℝ) 1))
    (∀ x, fμ x = ∑ j, m j * ψμ (∑ i, |x i - c j i|)) ∧
      (∀ τ, 0 ≤ τ →
        ψμ τ =
          (if τ ≤ μ then τ ^ (2 : ℕ) / (2 * μ) else τ - μ / 2)) := by
  classical
  intro Q2 norm2 d2 fμ ψμ
  have hIcc_comp : IsCompact (Set.Icc (0 : ℝ) 1) := isCompact_Icc
  have hIcc_bdd (τ : ℝ) :
      BddAbove
        ((fun γ : ℝ => γ * τ - (1 / 2 : ℝ) * μ * γ ^ (2 : ℕ)) '' Set.Icc (0 : ℝ) 1) := by
    have hcont :
        Continuous fun γ : ℝ => γ * τ - (1 / 2 : ℝ) * μ * γ ^ (2 : ℕ) := by
      continuity
    simpa using (hIcc_comp.image hcont).bddAbove
  have hd2_simp :
      ∀ u : Fin p → (Fin n → ℝ), d2 u = (1 / 2 : ℝ) * ∑ j, m j * ‖u j‖ ^ (2 : ℕ) := by
    intro u
    simpa [d2, norm2] using
      (dualProx_eq_half_sum_sq_norm m hm u)
  have hpsi_piece : ∀ τ : ℝ, 0 ≤ τ →
      ψμ τ = (if τ ≤ μ then τ ^ (2 : ℕ) / (2 * μ) else τ - μ / 2) := by
    intro τ hτ
    have hhalf : μ / 2 = (1 / 2 : ℝ) * μ := by ring
    simpa only [ψμ, huberOneSided_apply, Subtype.coe_mk, hhalf] using
      (huberOneSided_eq_piecewise ⟨μ, hμ⟩ hτ)
  have hmain : ∀ x : Fin n → ℝ, fμ x = ∑ j, m j * ψμ (∑ i, |x i - c j i|) := by
    intro x
    set F : (Fin p → (Fin n → ℝ)) → ℝ :=
      fun u => A x u - phihat u - μ * d2 u
    have hne : (F '' Q2).Nonempty := by
      refine ⟨F 0, ?_⟩
      refine ⟨0, ?_, rfl⟩
      intro j
      simp
    have hF_simp :
        ∀ u : Fin p → (Fin n → ℝ),
          F u =
            ∑ j, m j *
              ((∑ i, u j i * (x i - c j i)) -
                (1 / 2 : ℝ) * μ * ‖u j‖ ^ (2 : ℕ)) := by
      intro u
      have hA' : A x u = ∑ j, m j * (∑ i, u j i * x i) := hA x u
      have hphihat' : phihat u = ∑ j, m j * (∑ i, u j i * c j i) := hphihat u
      have hd2' : d2 u = (1 / 2 : ℝ) * ∑ j, m j * ‖u j‖ ^ (2 : ℕ) := hd2_simp u
      -- rewrite `A x u - phihat u` as a sum over blocks
      have hinner :
          ∀ j : Fin p,
            (∑ i, u j i * x i) - (∑ i, u j i * c j i) = ∑ i, u j i * (x i - c j i) := by
        intro j
        calc
          (∑ i, u j i * x i) - (∑ i, u j i * c j i) =
              ∑ i, (u j i * x i - u j i * c j i) := by
                simp [Finset.sum_sub_distrib]
          _ = ∑ i, u j i * (x i - c j i) := by
                refine Finset.sum_congr rfl ?_
                intro i hi
                simp [mul_sub]
      have hdiff :
          (∑ j, m j * (∑ i, u j i * x i)) - (∑ j, m j * (∑ i, u j i * c j i)) =
            ∑ j, m j * (∑ i, u j i * (x i - c j i)) := by
        calc
          (∑ j, m j * (∑ i, u j i * x i)) - (∑ j, m j * (∑ i, u j i * c j i)) =
              ∑ j, (m j * (∑ i, u j i * x i) - m j * (∑ i, u j i * c j i)) := by
                simp [Finset.sum_sub_distrib]
          _ = ∑ j, m j * ((∑ i, u j i * x i) - (∑ i, u j i * c j i)) := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                simp [mul_sub]
          _ = ∑ j, m j * (∑ i, u j i * (x i - c j i)) := by
                refine Finset.sum_congr rfl ?_
                intro j hj
                simp [hinner j]
      -- now combine with the `d2` term
      dsimp [F]
      rw [hA', hphihat', hd2']
      -- rewrite the difference of the first two sums using `hdiff`
      rw [hdiff]
      -- commute the scalar `μ` with `(1/2)`
      have hmuls :
          μ * ((1 / 2 : ℝ) * ∑ j, m j * ‖u j‖ ^ (2 : ℕ)) =
            (1 / 2 : ℝ) * μ * (∑ j, m j * ‖u j‖ ^ (2 : ℕ)) := by
        ring
      -- rewrite the remaining expression into a blockwise sum
      have hsplit :
          (∑ j, m j * (∑ i, u j i * (x i - c j i))) -
              (1 / 2 : ℝ) * μ * (∑ j, m j * ‖u j‖ ^ (2 : ℕ)) =
            ∑ j, m j *
              ((∑ i, u j i * (x i - c j i)) - (1 / 2 : ℝ) * μ * ‖u j‖ ^ (2 : ℕ)) := by
        -- rewrite the penalty term as a sum, then combine termwise
        calc
          (∑ j, m j * (∑ i, u j i * (x i - c j i))) -
              (1 / 2 : ℝ) * μ * (∑ j, m j * ‖u j‖ ^ (2 : ℕ)) =
              (∑ j, m j * (∑ i, u j i * (x i - c j i))) -
                ∑ j, ((1 / 2 : ℝ) * μ) * (m j * ‖u j‖ ^ (2 : ℕ)) := by
                  -- rewrite the scalar multiple of a finite sum
                  rw [Finset.mul_sum]
          _ = ∑ j,
                (m j * (∑ i, u j i * (x i - c j i)) -
                  ((1 / 2 : ℝ) * μ) * (m j * ‖u j‖ ^ (2 : ℕ))) := by
                  exact
                    (Finset.sum_sub_distrib
                      (f := fun j : Fin p => m j * (∑ i, u j i * (x i - c j i)))
                      (g := fun j : Fin p => ((1 / 2 : ℝ) * μ) * (m j * ‖u j‖ ^ (2 : ℕ)))).symm
          _ = ∑ j, m j *
                ((∑ i, u j i * (x i - c j i)) - (1 / 2 : ℝ) * μ * ‖u j‖ ^ (2 : ℕ)) := by
                  refine Finset.sum_congr rfl ?_
                  intro j hj
                  ring
      rw [hmuls]
      exact hsplit
    have hF_le :
        ∀ u ∈ Q2,
          F u ≤ ∑ j, m j * ψμ (∑ i, |x i - c j i|) := by
      intro u hu
      have hblock :
          ∀ j : Fin p,
            ((∑ i, u j i * (x i - c j i)) -
                  (1 / 2 : ℝ) * μ * ‖u j‖ ^ (2 : ℕ)) ≤
              ψμ (∑ i, |x i - c j i|) := by
        intro j
        have hdot :
            (∑ i, u j i * (x i - c j i)) ≤ ‖u j‖ * (∑ i, |x i - c j i|) :=
          CoordinatePairing.dot_le_norm_mul_sum_abs (u := u j) (y := fun i => x i - c j i)
        have hjmem : ‖u j‖ ∈ Set.Icc (0 : ℝ) 1 := ⟨norm_nonneg _, hu j⟩
        have hval_le :
            ((∑ i, u j i * (x i - c j i)) -
                  (1 / 2 : ℝ) * μ * ‖u j‖ ^ (2 : ℕ)) ≤
              (‖u j‖) * (∑ i, |x i - c j i|) - (1 / 2 : ℝ) * μ * (‖u j‖) ^ (2 : ℕ) := by
          linarith [hdot]
        have hmem :
            (‖u j‖ * (∑ i, |x i - c j i|) - (1 / 2 : ℝ) * μ * (‖u j‖) ^ (2 : ℕ)) ∈
              ((fun γ : ℝ =>
                    γ * (∑ i, |x i - c j i|) - (1 / 2 : ℝ) * μ * γ ^ (2 : ℕ)) ''
                Set.Icc (0 : ℝ) 1) := by
          exact ⟨‖u j‖, hjmem, rfl⟩
        have hle_sup :
            (‖u j‖ * (∑ i, |x i - c j i|) - (1 / 2 : ℝ) * μ * (‖u j‖) ^ (2 : ℕ)) ≤
              ψμ (∑ i, |x i - c j i|) := by
          exact le_csSup (hIcc_bdd (∑ i, |x i - c j i|)) hmem
        exact le_trans hval_le hle_sup
      have hsum_le :
          ∑ j, m j *
              ((∑ i, u j i * (x i - c j i)) -
                (1 / 2 : ℝ) * μ * ‖u j‖ ^ (2 : ℕ)) ≤
            ∑ j, m j * ψμ (∑ i, |x i - c j i|) := by
        refine Finset.sum_le_sum ?_
        intro j hj
        exact mul_le_mul_of_nonneg_left (hblock j) (hm j)
      -- conclude the bound on `F u` by rewriting with `hF_simp`
      calc
        F u =
            ∑ j, m j *
              ((∑ i, u j i * (x i - c j i)) - (1 / 2 : ℝ) * μ * ‖u j‖ ^ (2 : ℕ)) := hF_simp u
        _ ≤ ∑ j, m j * ψμ (∑ i, |x i - c j i|) := hsum_le
    have hupper :
        sSup (F '' Q2) ≤ ∑ j, m j * ψμ (∑ i, |x i - c j i|) := by
      refine csSup_le hne ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hF_le u hu
    have hlower :
        (∑ j, m j * ψμ (∑ i, |x i - c j i|)) ≤ sSup (F '' Q2) := by
      -- choose `u*` built from `γ* = min(1, τ/μ)`
      set γstar : Fin p → ℝ :=
        fun j => if (∑ i, |x i - c j i|) ≤ μ then (∑ i, |x i - c j i|) / μ else 1
      set uStar : Fin p → (Fin n → ℝ) :=
        fun j => (γstar j) • CoordinatePairing.signVertex (fun i => x i - c j i)
      have huStar : uStar ∈ Q2 := by
        intro j
        by_cases hτ : (∑ i, |x i - c j i|) ≤ μ
        · have hτ_nonneg : 0 ≤ ∑ i, |x i - c j i| := by
            refine Finset.sum_nonneg ?_
            intro i hi
            exact abs_nonneg _
          have hγ0 : 0 ≤ γstar j := by
            -- `γstar j = τ/μ` in this branch
            simpa only [γstar, hτ] using! div_nonneg hτ_nonneg (le_of_lt hμ)
          have hγ1 : γstar j ≤ 1 := by
            -- `τ/μ ≤ 1` when `τ ≤ μ` and `μ > 0`
            have hdiv : (∑ i, |x i - c j i|) / μ ≤ 1 := (div_le_one hμ).2 hτ
            simpa [γstar, hτ] using hdiv
          have hv : ‖CoordinatePairing.signVertex (fun i => x i - c j i)‖ ≤ (1 : ℝ) :=
            CoordinatePairing.norm_signVertex_le_one (y := fun i => x i - c j i)
          have hnorm :
              ‖uStar j‖ ≤ γstar j := by
            have : ‖uStar j‖ = |γstar j| * ‖CoordinatePairing.signVertex (fun i => x i - c j i)‖ := by
              simp [uStar, norm_smul]
            have habs : |γstar j| = γstar j := abs_of_nonneg hγ0
            calc
              ‖uStar j‖ = |γstar j| * ‖CoordinatePairing.signVertex (fun i => x i - c j i)‖ := this
              _ ≤ |γstar j| * 1 := by gcongr
              _ = γstar j := by simp [habs]
          exact le_trans hnorm hγ1
        · -- in the `μ < τ` regime, `γstar = 1`
          have hγ : γstar j = 1 := by simp [γstar, hτ]
          simpa [hγ, uStar] using CoordinatePairing.norm_signVertex_le_one (y := fun i => x i - c j i)
      have hF_ge : (∑ j, m j * ψμ (∑ i, |x i - c j i|)) ≤ F uStar := by
        have hF_simp_uStar :
            F uStar =
              ∑ j, m j *
                ((∑ i, uStar j i * (x i - c j i)) -
                  (1 / 2 : ℝ) * μ * ‖uStar j‖ ^ (2 : ℕ)) := hF_simp uStar
        have hterm :
            ∀ j : Fin p,
              ψμ (∑ i, |x i - c j i|) ≤
                (∑ i, uStar j i * (x i - c j i)) -
                  (1 / 2 : ℝ) * μ * ‖uStar j‖ ^ (2 : ℕ) := by
          intro j
          set τj : ℝ := ∑ i, |x i - c j i|
          have hτ_nonneg : 0 ≤ τj := by
            refine Finset.sum_nonneg ?_
            intro i hi
            exact abs_nonneg _
          have hτ_nonneg_sum : 0 ≤ ∑ i, |x i - c j i| := by
            simpa [τj] using hτ_nonneg
          have hdot :
              (∑ i, uStar j i * (x i - c j i)) = (γstar j) * τj := by
            calc
              ∑ i, uStar j i * (x i - c j i) =
                  ∑ i, (γstar j * CoordinatePairing.signVertex (fun i => x i - c j i) i) * (x i - c j i) := by
                    simp [uStar]
              _ =
                  ∑ i, γstar j * (CoordinatePairing.signVertex (fun i => x i - c j i) i * (x i - c j i)) := by
                    refine Finset.sum_congr rfl ?_
                    intro i hi
                    ring
              _ = γstar j * ∑ i, CoordinatePairing.signVertex (fun i => x i - c j i) i * (x i - c j i) := by
                    symm
                    exact
                      Finset.mul_sum (s := (Finset.univ : Finset (Fin n)))
                        (a := γstar j)
                        (f := fun i => CoordinatePairing.signVertex (fun i => x i - c j i) i * (x i - c j i))
              _ = γstar j * ∑ i, |x i - c j i| := by
                    simp [CoordinatePairing.sum_signVertex_mul]
              _ = (γstar j) * τj := by rfl
          have hnorm_le :
              ‖uStar j‖ ≤ γstar j := by
            by_cases hτ : τj ≤ μ
            · have hτ_sum : ∑ i, |x i - c j i| ≤ μ := by
                simpa [τj] using hτ
              have hγ : γstar j = (∑ i, |x i - c j i|) / μ := by
                simp [γstar, hτ_sum]
              have hγ0 : 0 ≤ γstar j := by
                simpa [hγ] using (div_nonneg hτ_nonneg_sum (le_of_lt hμ))
              have hv : ‖CoordinatePairing.signVertex (fun i => x i - c j i)‖ ≤ (1 : ℝ) :=
                CoordinatePairing.norm_signVertex_le_one (y := fun i => x i - c j i)
              have : ‖uStar j‖ = |γstar j| * ‖CoordinatePairing.signVertex (fun i => x i - c j i)‖ := by
                simp [uStar, norm_smul]
              have habs : |γstar j| = γstar j := abs_of_nonneg hγ0
              calc
                ‖uStar j‖ = |γstar j| * ‖CoordinatePairing.signVertex (fun i => x i - c j i)‖ := this
                _ ≤ |γstar j| * 1 := by gcongr
                _ = γstar j := by simp [habs]
            · have hτ_sum : ¬ ∑ i, |x i - c j i| ≤ μ := by
                simpa [τj] using hτ
              have hγ : γstar j = 1 := by simp [γstar, hτ_sum]
              -- `‖uStar‖ ≤ 1 = γstar`
              simpa [uStar, hγ] using CoordinatePairing.norm_signVertex_le_one (y := fun i => x i - c j i)
          have hpow : ‖uStar j‖ ^ (2 : ℕ) ≤ (γstar j) ^ (2 : ℕ) := by
            have h0 : 0 ≤ ‖uStar j‖ := norm_nonneg _
            have h1 : 0 ≤ γstar j := by
              by_cases hτ : τj ≤ μ
              · have hτ_sum : ∑ i, |x i - c j i| ≤ μ := by
                  simpa [τj] using hτ
                have hγ : γstar j = (∑ i, |x i - c j i|) / μ := by
                  simp [γstar, hτ_sum]
                simpa [hγ] using (div_nonneg hτ_nonneg_sum (le_of_lt hμ))
              · have hτ_sum : ¬ ∑ i, |x i - c j i| ≤ μ := by
                  simpa [τj] using hτ
                simp [γstar, hτ_sum]
            simpa [pow_two] using (mul_le_mul hnorm_le hnorm_le h0 h1)
          have hpen :
              - (1 / 2 : ℝ) * μ * (γstar j) ^ (2 : ℕ) ≤
                - (1 / 2 : ℝ) * μ * ‖uStar j‖ ^ (2 : ℕ) := by
            have hμ2 : 0 ≤ (1 / 2 : ℝ) * μ := by nlinarith [le_of_lt hμ]
            have : (1 / 2 : ℝ) * μ * ‖uStar j‖ ^ (2 : ℕ) ≤ (1 / 2 : ℝ) * μ * (γstar j) ^ (2 : ℕ) :=
              mul_le_mul_of_nonneg_left hpow hμ2
            linarith
          -- connect `ψμ τj` to `g (γstar j)`
          have hpsi :
              ψμ τj = (γstar j) * τj - (1 / 2 : ℝ) * μ * (γstar j) ^ (2 : ℕ) := by
            by_cases hτ : τj ≤ μ
            · have hpsi' : ψμ τj = τj ^ (2 : ℕ) / (2 * μ) := by
                simpa [hτ] using (hpsi_piece τj hτ_nonneg)
              have hμne : μ ≠ 0 := ne_of_gt hμ
              have hcalc :
                  (τj / μ) * τj - (1 / 2 : ℝ) * μ * (τj / μ) ^ (2 : ℕ) =
                    τj ^ (2 : ℕ) / (2 * μ) := by
                field_simp [hμne]
                ring
              calc
                ψμ τj = τj ^ (2 : ℕ) / (2 * μ) := hpsi'
                _ =
                    (τj / μ) * τj - (1 / 2 : ℝ) * μ * (τj / μ) ^ (2 : ℕ) := by
                      symm
                      exact hcalc
                _ = (γstar j) * τj - (1 / 2 : ℝ) * μ * (γstar j) ^ (2 : ℕ) := by
                      have hτ_sum : ∑ i, |x i - c j i| ≤ μ := by
                        simpa [τj] using hτ
                      simp [γstar, hτ_sum, τj]
            · have hpsi' : ψμ τj = τj - μ / 2 := by
                simpa [hτ] using (hpsi_piece τj hτ_nonneg)
              have hpsi'' : ψμ τj = τj - (1 / 2 : ℝ) * μ := by
                simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hpsi'
              calc
                ψμ τj = τj - (1 / 2 : ℝ) * μ := hpsi''
                _ = (γstar j) * τj - (1 / 2 : ℝ) * μ * (γstar j) ^ (2 : ℕ) := by
                      have hτ_sum : ¬ ∑ i, |x i - c j i| ≤ μ := by
                        simpa [τj] using hτ
                      simp [γstar, hτ_sum, τj, mul_comm, mul_left_comm]
          have :
              (γstar j) * τj - (1 / 2 : ℝ) * μ * (γstar j) ^ (2 : ℕ) ≤
                (γstar j) * τj - (1 / 2 : ℝ) * μ * ‖uStar j‖ ^ (2 : ℕ) := by
            linarith [hpen]
          simpa [τj, hpsi, hdot] using this
        have hsum :
            ∑ j, m j * ψμ (∑ i, |x i - c j i|) ≤
              ∑ j, m j *
                ((∑ i, uStar j i * (x i - c j i)) -
                  (1 / 2 : ℝ) * μ * ‖uStar j‖ ^ (2 : ℕ)) := by
          refine Finset.sum_le_sum ?_
          intro j hj
          exact mul_le_mul_of_nonneg_left (hterm j) (hm j)
        simpa [hF_simp_uStar] using hsum
      have hbd : BddAbove (F '' Q2) := by
        refine ⟨∑ j, m j * ψμ (∑ i, |x i - c j i|), ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        exact hF_le u hu
      have hmem : F uStar ∈ (F '' Q2) := ⟨uStar, huStar, rfl⟩
      have hle_sup : F uStar ≤ sSup (F '' Q2) := le_csSup hbd hmem
      exact le_trans hF_ge hle_sup
    have :
        fμ x = ∑ j, m j * ψμ (∑ i, |x i - c j i|) := by
      -- unwrap `fμ` and the definition of `SmoothedMaxFunction`
      have : fμ x = sSup (F '' Q2) := by simp [fμ, SmoothedMaxFunction, F]
      -- combine bounds
      have hle : fμ x ≤ ∑ j, m j * ψμ (∑ i, |x i - c j i|) := by
        simpa [this] using hupper
      have hge : (∑ j, m j * ψμ (∑ i, |x i - c j i|)) ≤ fμ x := by
        simpa [this] using hlower
      exact le_antisymm hle hge
    exact this
  refine ⟨hmain, ?_⟩
  exact hpsi_piece

section EuclideanProx

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- Half the squared norm is strongly convex with modulus one on the centered norm ball. -/
theorem primalProx_strongConvexOn (rbar : ℝ) :
    StrongConvexOn {x : E | ‖x‖ ≤ rbar} 1 (fun x : E => (1 / 2 : ℝ) * ‖x‖ ^ 2) := by
  have hconv : Convex ℝ {x : E | ‖x‖ ≤ rbar} := by
    simpa only [Metric.closedBall, dist_zero_right] using
      (convex_closedBall (0 : E) rbar)
  have hs := norm_sq_strongConvexOn_univ (H := E)
  change UniformConvexOn _ (fun r => (1 : ℝ) / 2 * r ^ 2) _
  refine ⟨hconv, ?_⟩
  intro x _ y _ a b ha hb hab
  have h := hs.2 (x := x) (y := y) (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at h ⊢
  change ‖a • x + b • y‖ ^ 2 ≤
    a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ((2 : ℝ) / 2 * ‖x - y‖ ^ 2) at h
  linarith only [h]

/-- The weighted quadratic dual prox-function satisfies the Jensen identity with
modulus one in the weighted tuple norm. -/
theorem dualProx_jensen_eq (weights : ContinuousLocationWeights ι) (u v : ι → E)
    (a b : ℝ) (_ha : 0 ≤ a) (_hb : 0 ≤ b) (hab : a + b = 1) :
    continuousLocationDualProxFunction E weights (a • u + b • v) =
      a * continuousLocationDualProxFunction E weights u +
        b * continuousLocationDualProxFunction E weights v -
        (a * b / 2) * (continuousLocationDualTupleNorm E weights (u - v)) ^ 2 := by
  have hb' : 1 - a = b := by linarith
  have hsum_nonneg : 0 ≤ ∑ j, (weights j : ℝ) * ‖(u - v) j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (weights j).2.le (sq_nonneg _)
  simp only [continuousLocationDualProxFunction_eq_half_weighted_sum_sq_norm,
    continuousLocationDualTupleNorm_def, Real.sq_sqrt hsum_nonneg]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := InnerProductSpace.norm_sq_affine_combination (u j) (v j) a
  rw [hb'] at hj
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply]
  linear_combination ((1 / 2 : ℝ) * (weights j : ℝ)) * hj

/-- For the primal norm and the weighted dual tuple norm, the signed coupling
supremum on the two unit spheres is the square root of the total population. -/
theorem weightedPairingSup_eq_sqrt_totalPopulation [Nontrivial E]
    (weights : ContinuousLocationWeights ι) :
    sSup {r : ℝ | ∃ x : E, ∃ u : ι → E,
      ‖x‖ = 1 ∧ continuousLocationDualTupleNorm E weights u = 1 ∧
        r = continuousLocationSmoothingMap E weights x u} =
      Real.sqrt (continuousLocationTotalPopulation weights) := by
  let P := continuousLocationTotalPopulation weights
  let S : Set ℝ := {r | ∃ x : E, ∃ u : ι → E,
    ‖x‖ = 1 ∧ continuousLocationDualTupleNorm E weights u = 1 ∧
      r = continuousLocationSmoothingMap E weights x u}
  change sSup S = Real.sqrt P
  have hm (j : ι) : 0 ≤ (weights j : ℝ) := (weights j).2.le
  have hP : 0 ≤ P := Finset.sum_nonneg fun j _ => hm j
  have hQ (u : ι → E) : 0 ≤ ∑ j, (weights j : ℝ) * ‖u j‖ ^ 2 :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hm j) (sq_nonneg _)
  by_cases hzero : P = 0
  · have hw (j : ι) : (weights j : ℝ) = 0 := by
      have hle : (weights j : ℝ) ≤ P :=
        Finset.single_le_sum (fun i _ => hm i) (Finset.mem_univ j)
      rw [hzero] at hle
      exact le_antisymm hle (hm j)
    have hS : S = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro r ⟨x, u, hx, hu, hr⟩
      simp [continuousLocationDualTupleNorm_def, hw] at hu
    simp [hS, hzero, Real.sSup_empty]
  have hsqrt : 0 < Real.sqrt P := Real.sqrt_pos.2 (lt_of_le_of_ne hP (Ne.symm hzero))
  have hsqrt_sq : (Real.sqrt P) ^ 2 = P := Real.sq_sqrt hP
  have hupper : ∀ r ∈ S, r ≤ Real.sqrt P := by
    rintro r ⟨x, u, hx, hu, rfl⟩
    have hu_sq : (∑ j, (weights j : ℝ) * ‖u j‖ ^ 2) = 1 := by
      have h := congrArg (fun t : ℝ => t ^ 2) hu
      simpa only [continuousLocationDualTupleNorm_def, Real.sq_sqrt (hQ u), one_pow] using h
    have hcs :
        (∑ j, (weights j : ℝ) * ‖u j‖) ^ 2 ≤
          (∑ j, (weights j : ℝ)) * ∑ j, (weights j : ℝ) * ‖u j‖ ^ 2 := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (fun j _ => hm j) (fun j _ => mul_nonneg (hm j) (sq_nonneg _)) ?_
      intro j _
      exact le_of_eq (by ring)
    rw [hu_sq, mul_one] at hcs
    change (∑ j, (weights j : ℝ) * ‖u j‖) ^ 2 ≤ P at hcs
    rw [continuousLocationSmoothingMap_apply]
    calc
      _ ≤ ∑ j, (weights j : ℝ) * ‖u j‖ := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hm j)
        simpa only [hx, mul_one] using real_inner_le_norm (u j) x
      _ ≤ Real.sqrt P := by
        rw [← hsqrt_sq] at hcs
        exact le_of_pow_le_pow_left₀ two_ne_zero hsqrt.le hcs
  obtain ⟨x, hx⟩ := exists_ne (0 : E)
  let e : E := (‖x‖⁻¹ : ℝ) • x
  have he : ‖e‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hx
  let u : ι → E := fun _ => (Real.sqrt P)⁻¹ • e
  have hu (j : ι) : ‖u j‖ = (Real.sqrt P)⁻¹ := by
    simp [u, norm_smul, he, Real.norm_eq_abs, abs_of_nonneg hsqrt.le]
  have hu_weighted : continuousLocationDualTupleNorm E weights u = 1 := by
    have hsum : (∑ j, (weights j : ℝ) * ‖u j‖ ^ 2) = 1 := by
      simp only [hu, ← Finset.sum_mul]
      change P * (Real.sqrt P)⁻¹ ^ 2 = 1
      rw [inv_pow, hsqrt_sq, mul_inv_cancel₀ hzero]
    rw [continuousLocationDualTupleNorm_def, hsum, Real.sqrt_one]
  have hmem : Real.sqrt P ∈ S := by
    refine ⟨e, u, he, hu_weighted, ?_⟩
    rw [continuousLocationSmoothingMap_apply]
    simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
      ← Finset.sum_mul]
    change Real.sqrt P = P * (Real.sqrt P)⁻¹
    symm
    calc
      P * (Real.sqrt P)⁻¹ = (Real.sqrt P) ^ 2 * (Real.sqrt P)⁻¹ := by rw [hsqrt_sq]
      _ = Real.sqrt P := by
        rw [pow_two, mul_assoc, mul_inv_cancel₀ hsqrt.ne', mul_one]
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hupper) (le_csSup ⟨_, hupper⟩ hmem)

/-- A smoothing gap estimate using the Euclidean prox suprema and the weighted
coupling supremum gives the objective and population-rescaled gap bounds. -/
theorem euclideanProxGapBound [Nontrivial E] (weights : ContinuousLocationWeights ι)
    (centers : ι → E) (rbar : ℝ) (N : ℕ) (xhat : E) (hrbar : 0 ≤ rbar) :
    let D1 := sSup ((fun x : E => (1 / 2 : ℝ) * ‖x‖ ^ 2) '' {x | ‖x‖ ≤ rbar})
    let D2 := dualProxSup E weights
    let L := sSup {r : ℝ | ∃ x : E, ∃ u : ι → E,
      ‖x‖ = 1 ∧ continuousLocationDualTupleNorm E weights u = 1 ∧
        r = continuousLocationSmoothingMap E weights x u}
    let P := continuousLocationTotalPopulation weights
    let f : E → ℝ := fun x => ∑ j, (weights j : ℝ) * ‖x - centers j‖
    let fstar := optimalValue (fun j => (weights j : ℝ)) centers rbar
    f xhat - fstar ≤ (4 * L) / ((N : ℝ) + 1) * Real.sqrt (D1 * D2) →
      D1 = (1 / 2 : ℝ) * rbar ^ 2 ∧ D2 = (1 / 2 : ℝ) * P ∧
        f xhat - fstar ≤ (2 * P * rbar) / ((N : ℝ) + 1) ∧
        (1 / P) * f xhat - (1 / P) * fstar ≤ (2 * rbar) / ((N : ℝ) + 1) := by
  intro D1 D2 L P f fstar hgap
  have hD1 : D1 = (1 / 2 : ℝ) * rbar ^ 2 := primalProxSup_eq_half_radius_sq E rbar hrbar
  have hD2 : D2 = (1 / 2 : ℝ) * P := by
    simpa only [div_eq_mul_inv, one_mul, mul_comm] using
      (dualProxSup_eq_half_totalPopulation E weights)
  have hL : L = Real.sqrt P := weightedPairingSup_eq_sqrt_totalPopulation weights
  have hP : 0 ≤ P := Finset.sum_nonneg fun j _ => (weights j).2.le
  rw [hL, hD1, hD2, rate_sqrt_simplify P rbar hP hrbar N] at hgap
  exact ⟨hD1, hD2, hgap, ftilde_bound_from_f_bound hP hrbar hgap⟩

end EuclideanProx

end ContinuousLocation

end
