module

public import Mathlib.Analysis.Normed.Module.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import ReasLib.Analysis.Convex.RegularizedMax
public import ReasLib.Analysis.SpecialFunctions.Huber
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import ReasLib.Analysis.Convex.Conjugate.Huber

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

end
