/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convex.Subgradient
public import ReasLib.Optimization.Algorithms.Subgradient.Stepsize
public import ReasLib.Optimization.BestValue
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Group.Bounds
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projected subgradient trajectories with a retraction

A feasible retraction on real coordinate vectors is required to reduce or
preserve distance to each feasible comparison point. This is enough to
derive the one-step squared-distance estimate and a telescoping bound on
the stepsize-weighted objective gaps.

With bounded feasible subgradients, nonnegative stepsizes tending to zero,
and divergent stepsize sums, the running best objective value converges
to the infimum of the feasible values. The comparison points can approach
the infimum without attaining it.
-/

@[expose] public section

open Topology WithLp
open scoped BigOperators

namespace ReasLib.Optimization.Subgradient

variable {n : ℕ}

/-- The Euclidean norm on `Fin n → ℝ`, realized via the canonical
embedding into `EuclideanSpace ℝ (Fin n)`. -/
noncomputable abbrev coordNorm (x : Fin n → ℝ) : ℝ :=
  ‖toLp 2 x‖

/-- Unfolding `coordNorm` identifies it with the norm of the
canonical `toLp 2` image. -/
theorem coordNorm_eq_norm_toLp
    (x : Fin n → ℝ) :
    coordNorm x = ‖toLp 2 x‖ :=
  rfl

/-- The Euclidean distance on `Fin n → ℝ`, realized through the
canonical `toLp 2` embedding into `EuclideanSpace ℝ (Fin n)`. -/
noncomputable abbrev coordDist
    (x y : Fin n → ℝ) : ℝ :=
  dist (toLp 2 x) (toLp 2 y)

/-- Unfolding `coordDist` identifies it with the distance between
the corresponding Euclidean-space points. -/
theorem coordDist_eq_dist_toLp
    (x y : Fin n → ℝ) :
    coordDist x y = dist (toLp 2 x) (toLp 2 y) :=
  rfl

/-- The Euclidean inner product on `Fin n → ℝ` agrees with the
coordinatewise dot-product formula. -/
theorem inner_toLp_eq_sum_mul
    (x y : Fin n → ℝ) :
    inner ℝ (toLp 2 x) (toLp 2 y) = ∑ i, x i * y i := by
  simpa [dotProduct, mul_comm] using EuclideanSpace.inner_toLp_toLp x y

/-- A projection operator onto `P` together with the Euclidean distance property that
projecting does not increase the distance to points already in `P`. -/
structure ProjectionOnto (P : Set (Fin n → ℝ)) where
  toFun : (Fin n → ℝ) → (Fin n → ℝ)
  mapsTo : Set.MapsTo toFun Set.univ P
  dist_le : ∀ x y, y ∈ P → coordDist (toFun x) y ≤ coordDist x y

namespace ProjectionOnto

/-- Applying a projection operator lands in the feasible set. -/
theorem map_mem
    {P : Set (Fin n → ℝ)}
    (proj : ProjectionOnto P)
    (x : Fin n → ℝ) :
    proj.toFun x ∈ P :=
  proj.mapsTo (by simp)

/-- Apply the projection and regard its output as a point of the feasible set. -/
def toSubtype {P : Set (Fin n → ℝ)} (proj : ProjectionOnto P) (x : Fin n → ℝ) : P :=
  ⟨proj.toFun x, proj.map_mem x⟩

/-- The underlying ambient vector of the feasible output is the value of the projection map. -/
theorem toSubtype_val {P : Set (Fin n → ℝ)} (proj : ProjectionOnto P) (x : Fin n → ℝ) :
    (proj.toSubtype x).val = proj.toFun x :=
  rfl

end ProjectionOnto

/-- One projected subgradient step from `x` with chosen subgradient `s` and stepsize `α`. -/
def projectedStep
    {P : Set (Fin n → ℝ)}
    (proj : ProjectionOnto P)
    (x s : Fin n → ℝ)
    (α : ℝ) : Fin n → ℝ :=
  proj.toFun (fun i ↦ x i - α * s i)

/-- A projected subgradient step always lies in the feasible set `P`. -/
theorem projectedStep_mem
    {P : Set (Fin n → ℝ)}
    (proj : ProjectionOnto P)
    (x s : Fin n → ℝ)
    (α : ℝ) :
    projectedStep proj x s α ∈ P :=
  proj.map_mem _

/-- `IsProjectedTrajectory g P proj α x s` means that `x` starts in `P` and evolves
by projected subgradient steps for `g` with stepsizes `α` and chosen subgradients `s`. -/
def IsProjectedTrajectory
    (g : (Fin n → ℝ) → ℝ)
    (P : Set (Fin n → ℝ))
    (proj : ProjectionOnto P)
    (α : ℕ → ℝ)
    (x s : ℕ → Fin n → ℝ) : Prop :=
  x 0 ∈ P ∧
    ∀ t : ℕ,
      ReasLib.Analysis.Convex.is_subgradient_on g P (x t) (s t) ∧
        x (t + 1) = projectedStep proj (x t) (s t) (α t)

/-- Unfolding `IsProjectedTrajectory` gives the stagewise projected-subgradient
update rule together with the subgradient condition at each iterate. -/
theorem isProjectedTrajectory_iff
    (g : (Fin n → ℝ) → ℝ)
    (P : Set (Fin n → ℝ))
    (proj : ProjectionOnto P)
    (α : ℕ → ℝ)
    (x s : ℕ → Fin n → ℝ) :
    IsProjectedTrajectory g P proj α x s ↔
      x 0 ∈ P ∧
        ∀ t : ℕ,
          ReasLib.Analysis.Convex.is_subgradient_on g P (x t) (s t) ∧
            x (t + 1) = projectedStep proj (x t) (s t) (α t) :=
  Iff.rfl

namespace IsProjectedTrajectory

/-- The initial iterate of a projected subgradient method sequence lies in the feasible set. -/
theorem zero_mem
    {g : (Fin n → ℝ) → ℝ}
    {P : Set (Fin n → ℝ)}
    {proj : ProjectionOnto P}
    {α : ℕ → ℝ}
    {x s : ℕ → Fin n → ℝ}
    (hmethod : IsProjectedTrajectory g P proj α x s) :
    x 0 ∈ P :=
  hmethod.1

/-- Each chosen direction in a projected subgradient method sequence is a subgradient at the
current iterate. -/
theorem is_subgradient_on
    {g : (Fin n → ℝ) → ℝ}
    {P : Set (Fin n → ℝ)}
    {proj : ProjectionOnto P}
    {α : ℕ → ℝ}
    {x s : ℕ → Fin n → ℝ}
    (hmethod : IsProjectedTrajectory g P proj α x s)
    (t : ℕ) :
    ReasLib.Analysis.Convex.is_subgradient_on g P (x t) (s t) :=
  (hmethod.2 t).1

/-- Each projected subgradient iterate is obtained from the previous iterate by one projected
subgradient step. -/
theorem step_eq
    {g : (Fin n → ℝ) → ℝ}
    {P : Set (Fin n → ℝ)}
    {proj : ProjectionOnto P}
    {α : ℕ → ℝ}
    {x s : ℕ → Fin n → ℝ}
    (hmethod : IsProjectedTrajectory g P proj α x s)
    (t : ℕ) :
    x (t + 1) = projectedStep proj (x t) (s t) (α t) :=
  (hmethod.2 t).2

/-- Every iterate after the initial point of a projected subgradient method sequence remains in
the feasible set. -/
theorem succ_mem
    {g : (Fin n → ℝ) → ℝ}
    {P : Set (Fin n → ℝ)}
    {proj : ProjectionOnto P}
    {α : ℕ → ℝ}
    {x s : ℕ → Fin n → ℝ}
    (hmethod : IsProjectedTrajectory g P proj α x s)
    (t : ℕ) :
    x (t + 1) ∈ P := by
  rw [step_eq hmethod t]
  exact projectedStep_mem proj (x t) (s t) (α t)

/-- Every iterate of a projected subgradient method sequence stays in the
feasible set `P`. -/
theorem mem
    {g : (Fin n → ℝ) → ℝ}
    {P : Set (Fin n → ℝ)}
    {proj : ProjectionOnto P}
    {α : ℕ → ℝ}
    {x s : ℕ → Fin n → ℝ}
    (hmethod : IsProjectedTrajectory g P proj α x s) :
    ∀ t : ℕ, x t ∈ P
  | 0 => hmethod.zero_mem
  | t + 1 => hmethod.succ_mem t

end IsProjectedTrajectory

/-- A greatest lower bound of `g '' P` can be approximated from above by
feasible objective values. -/
private lemma existsFeasible_lt_add_of_isGLB
    (g : (Fin n → ℝ) → ℝ)
    (P : Set (Fin n → ℝ))
    {gStar eps : ℝ}
    (hfinite : IsGLB (g '' P) gStar)
    (hε : 0 < eps) :
    ∃ y ∈ P, g y < gStar + eps := by
  -- Approximate the GLB by a point of the image set lying in the short interval above it.
  rcases hfinite.exists_between_self_add hε with ⟨z, hz, _, hzlt⟩
  rcases hz with ⟨y, hy, rfl⟩
  exact ⟨y, hy, hzlt⟩

/-- One projected subgradient step satisfies the squared-distance
recursion against any feasible comparison point `y ∈ P`. -/
lemma projectedStep_sqDist_le
    (g : (Fin n → ℝ) → ℝ)
    (P : Set (Fin n → ℝ))
    (proj : ProjectionOnto P)
    (x s y xNext : Fin n → ℝ)
    (α : ℝ)
    (S : NNReal)
    (hy : y ∈ P)
    (hsubgrad : ReasLib.Analysis.Convex.is_subgradient_on g P x s)
    (hstep : xNext = projectedStep proj x s α)
    (hα : 0 ≤ α)
    (hS : coordNorm s ≤ S) :
    coordDist xNext y ^ 2 ≤
      coordDist x y ^ 2 - 2 * α * (g x - g y) + α ^ 2 * (S : ℝ) ^ 2 := by
  -- First compare the projected point with the unprojected affine step.
  have hproj :
      coordDist xNext y ≤ coordDist (fun i ↦ x i - α * s i) y := by
    rw [hstep]
    exact proj.dist_le _ _ hy
  have hprojSq :
      coordDist xNext y ^ 2 ≤ coordDist (fun i ↦ x i - α * s i) y ^ 2 := by
    exact sq_le_sq.mpr (by
      simpa [abs_of_nonneg dist_nonneg] using hproj)
  -- Rewrite the subgradient inequality into the inner-product cross-term bound.
  have hsumGap :
      g x - g y ≤ ∑ i, (x i - y i) * s i := by
    have hgy := hsubgrad y hy
    have hsum :
        ∑ i, s i * (y i - x i) = -∑ i, (x i - y i) * s i := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro i hi
      ring
    rw [hsum] at hgy
    have hgy' : g x + (-(∑ i, (x i - y i) * s i)) ≤ g y := hgy
    nlinarith
  have hinner :
      inner ℝ (toLp 2 x - toLp 2 y) (toLp 2 s) = ∑ i, (x i - y i) * s i := by
    simpa only [WithLp.toLp_sub, Pi.sub_apply] using inner_toLp_eq_sum_mul (x - y) s
  have hcross :
      g x - g y ≤ inner ℝ (toLp 2 x - toLp 2 y) (toLp 2 s) := by
    rw [hinner]
    exact hsumGap
  -- Bound the quadratic subgradient term by the uniform norm bound `S`.
  have hnorm :
      ‖toLp 2 s‖ ≤ (S : ℝ) := by
    simpa [coordNorm_eq_norm_toLp] using hS
  have hnormSq :
      ‖toLp 2 s‖ ^ 2 ≤ (S : ℝ) ^ 2 := by
    exact sq_le_sq.mpr (by
      simpa [abs_of_nonneg (by positivity : 0 ≤ ‖toLp 2 s‖),
        abs_of_nonneg (show 0 ≤ (S : ℝ) by exact_mod_cast S.2)] using hnorm)
  have hquad :
      α ^ 2 * ‖toLp 2 s‖ ^ 2 ≤ α ^ 2 * (S : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hnormSq (sq_nonneg α)
  -- Expand the squared norm of the affine step and insert the two bounds above.
  have hvec :
      toLp 2 (fun i ↦ x i - α * s i) - toLp 2 y =
        (toLp 2 x - toLp 2 y) - α • toLp 2 s := by
    ext i
    simp
    ring
  have hraw :
      coordDist (fun i ↦ x i - α * s i) y ^ 2 =
        coordDist x y ^ 2 - 2 * α * inner ℝ (toLp 2 x - toLp 2 y) (toLp 2 s) +
          α ^ 2 * ‖toLp 2 s‖ ^ 2 := by
    calc
      coordDist (fun i ↦ x i - α * s i) y ^ 2
          = ‖toLp 2 (fun i ↦ x i - α * s i) - toLp 2 y‖ ^ 2 := by
              rw [coordDist_eq_dist_toLp, dist_eq_norm]
      _ = ‖(toLp 2 x - toLp 2 y) - α • toLp 2 s‖ ^ 2 := by
            rw [hvec]
      _ = ‖toLp 2 x - toLp 2 y‖ ^ 2 -
            2 * inner ℝ (toLp 2 x - toLp 2 y) (α • toLp 2 s) +
              ‖α • toLp 2 s‖ ^ 2 := by
            rw [norm_sub_sq_real]
      _ = ‖toLp 2 x - toLp 2 y‖ ^ 2 -
            2 * α * inner ℝ (toLp 2 x - toLp 2 y) (toLp 2 s) +
              α ^ 2 * ‖toLp 2 s‖ ^ 2 := by
            rw [inner_smul_right]
            have hsmul :
                ‖α • toLp 2 s‖ ^ 2 = α ^ 2 * ‖toLp 2 s‖ ^ 2 := by
              rw [norm_smul, Real.norm_of_nonneg hα]
              ring
            rw [hsmul]
            ring_nf
      _ = coordDist x y ^ 2 -
            2 * α * inner ℝ (toLp 2 x - toLp 2 y) (toLp 2 s) +
              α ^ 2 * ‖toLp 2 s‖ ^ 2 := by
            rw [coordDist_eq_dist_toLp, dist_eq_norm]
  have hrawLe :
      coordDist (fun i ↦ x i - α * s i) y ^ 2 ≤
        coordDist x y ^ 2 - 2 * α * (g x - g y) + α ^ 2 * (S : ℝ) ^ 2 := by
    rw [hraw]
    nlinarith [hcross, hquad]
  exact hprojSq.trans hrawLe

/-- The one-step squared-distance recursion can be rearranged into a
bound on the current objective gap. -/
lemma projectedStep_gap_le
    (g : (Fin n → ℝ) → ℝ)
    (P : Set (Fin n → ℝ))
    (proj : ProjectionOnto P)
    (x s y xNext : Fin n → ℝ)
    (α : ℝ)
    (S : NNReal)
    (hy : y ∈ P)
    (hsubgrad : ReasLib.Analysis.Convex.is_subgradient_on g P x s)
    (hstep : xNext = projectedStep proj x s α)
    (hα : 0 ≤ α)
    (hS : coordNorm s ≤ S) :
    2 * α * (g x - g y) ≤
      coordDist x y ^ 2 - coordDist xNext y ^ 2 + α ^ 2 * (S : ℝ) ^ 2 := by
  -- Move the squared-distance term to the right-hand side of the one-step recursion.
  have hsq := projectedStep_sqDist_le g P proj x s y xNext α S hy hsubgrad hstep hα hS
  nlinarith

/-- Summing the one-step recursion yields a telescoped bound for the
weighted current gaps against a feasible comparison point `y ∈ P`. -/
lemma weightedGapSum_le
    (g : (Fin n → ℝ) → ℝ)
    (P : Set (Fin n → ℝ))
    (proj : ProjectionOnto P)
    (α : ℕ → ℝ)
    (x s : ℕ → Fin n → ℝ)
    (S : NNReal)
    (hmethod : IsProjectedTrajectory g P proj α x s)
    (hα_nonneg : ∀ t : ℕ, 0 ≤ α t)
    (hbounded :
      ∀ ⦃y subg : Fin n → ℝ⦄,
        y ∈ P →
          ReasLib.Analysis.Convex.is_subgradient_on g P y subg →
            coordNorm subg ≤ S)
    {y : Fin n → ℝ}
    (hy : y ∈ P)
    (k : ℕ) :
    2 * (∑ t ∈ Finset.range (k + 1), α t * (g (x t) - g y)) ≤
      coordDist (x 0) y ^ 2 - coordDist (x (k + 1)) y ^ 2 +
        (S : ℝ) ^ 2 * ∑ t ∈ Finset.range (k + 1), α t ^ 2 := by
  induction k with
  | zero =>
      -- The base case is exactly the one-step recursion at `t = 0`.
      have hsubgrad : ReasLib.Analysis.Convex.is_subgradient_on g P (x 0) (s 0) := hmethod.is_subgradient_on 0
      have hnorm : coordNorm (s 0) ≤ S := hbounded (hmethod.mem 0) hsubgrad
      simpa [Finset.sum_range_one, hmethod.step_eq 0, mul_comm, mul_left_comm, mul_assoc] using
        projectedStep_gap_le g P proj (x 0) (s 0) y (x 1) (α 0) S hy hsubgrad
          (hmethod.step_eq 0) (hα_nonneg 0) hnorm
  | succ k ih =>
      -- Add the next one-step recursion and let the distance terms telescope.
      have hsubgrad : ReasLib.Analysis.Convex.is_subgradient_on g P (x (k + 1)) (s (k + 1)) :=
        hmethod.is_subgradient_on (k + 1)
      have hnorm : coordNorm (s (k + 1)) ≤ S :=
        hbounded (hmethod.mem (k + 1)) hsubgrad
      have hstep :
          2 * α (k + 1) * (g (x (k + 1)) - g y) ≤
            coordDist (x (k + 1)) y ^ 2 - coordDist (x (k + 2)) y ^ 2 +
              α (k + 1) ^ 2 * (S : ℝ) ^ 2 := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          projectedStep_gap_le g P proj (x (k + 1)) (s (k + 1)) y (x (k + 2))
            (α (k + 1)) S hy hsubgrad (hmethod.step_eq (k + 1)) (hα_nonneg (k + 1)) hnorm
      calc
        2 * (∑ t ∈ Finset.range (k + 2), α t * (g (x t) - g y))
            = 2 * (∑ t ∈ Finset.range (k + 1), α t * (g (x t) - g y)) +
                2 * α (k + 1) * (g (x (k + 1)) - g y) := by
                  rw [Finset.sum_range_succ]
                  ring
        _ ≤ (coordDist (x 0) y ^ 2 - coordDist (x (k + 1)) y ^ 2 +
              (S : ℝ) ^ 2 * ∑ t ∈ Finset.range (k + 1), α t ^ 2) +
              (coordDist (x (k + 1)) y ^ 2 - coordDist (x (k + 2)) y ^ 2 +
                α (k + 1) ^ 2 * (S : ℝ) ^ 2) := by
              gcongr
        _ = coordDist (x 0) y ^ 2 - coordDist (x (k + 2)) y ^ 2 +
              (S : ℝ) ^ 2 * ∑ t ∈ Finset.range (k + 2), α t ^ 2 := by
              conv_lhs => rw [Finset.sum_range_succ]
              conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
              ring_nf

/-- The telescoped current-gap estimate also bounds the weighted gap of
the running best value `g_best^k`. -/
lemma bestValue_weightedGap_le
    (g : (Fin n → ℝ) → ℝ)
    (P : Set (Fin n → ℝ))
    (proj : ProjectionOnto P)
    (α : ℕ → ℝ)
    (x s : ℕ → Fin n → ℝ)
    (S : NNReal)
    (hmethod : IsProjectedTrajectory g P proj α x s)
    (hα_nonneg : ∀ t : ℕ, 0 ≤ α t)
    (hbounded :
      ∀ ⦃y subg : Fin n → ℝ⦄,
        y ∈ P →
          ReasLib.Analysis.Convex.is_subgradient_on g P y subg →
            coordNorm subg ≤ S)
    {y : Fin n → ℝ}
    (hy : y ∈ P)
    (k : ℕ) :
    2 * ((Finset.range (k + 1)).sum α) * (best_achieved_function_value g x k - g y) ≤
      coordDist (x 0) y ^ 2 + (S : ℝ) ^ 2 * ∑ t ∈ Finset.range (k + 1), α t ^ 2 := by
  -- Compare the constant `g_best^k` term-by-term with the current gaps and use the telescoped sum.
  have hbest :
      ∑ t ∈ Finset.range (k + 1), α t * (best_achieved_function_value g x k - g y) ≤
        ∑ t ∈ Finset.range (k + 1), α t * (g (x t) - g y) := by
    refine Finset.sum_le_sum ?_
    intro t ht
    have hbestLe : best_achieved_function_value g x k ≤ g (x t) :=
      best_achieved_function_value_le_objective_value g x k t ht
    exact mul_le_mul_of_nonneg_left (by linarith) (hα_nonneg t)
  have hcurrent :=
    weightedGapSum_le g P proj α x s S hmethod hα_nonneg hbounded hy k
  calc
    2 * ((Finset.range (k + 1)).sum α) * (best_achieved_function_value g x k - g y)
        = 2 * ∑ t ∈ Finset.range (k + 1), α t * (best_achieved_function_value g x k - g y) := by
            rw [mul_assoc, ← Finset.sum_mul]
    _ ≤ 2 * ∑ t ∈ Finset.range (k + 1), α t * (g (x t) - g y) := by
          exact mul_le_mul_of_nonneg_left hbest (by positivity)
    _ ≤ coordDist (x 0) y ^ 2 - coordDist (x (k + 1)) y ^ 2 +
          (S : ℝ) ^ 2 * ∑ t ∈ Finset.range (k + 1), α t ^ 2 := hcurrent
    _ ≤ coordDist (x 0) y ^ 2 + (S : ℝ) ^ 2 * ∑ t ∈ Finset.range (k + 1), α t ^ 2 := by
          nlinarith [sq_nonneg (coordDist (x (k + 1)) y)]

/-- The running best value of a projected subgradient trajectory tends to the greatest lower bound
of the feasible objective values when all relative subgradients at feasible points have norm at most
`S` and the nonnegative stepsizes tend to zero with divergent prefix sums. -/
theorem projected_best_value_tendsto
    (g : (Fin n → ℝ) → ℝ)
    (P : Set (Fin n → ℝ))
    (proj : ProjectionOnto P)
    (α : ℕ → ℝ)
    (x s : ℕ → Fin n → ℝ)
    (gStar : ℝ)
    (S : NNReal)
    (hfinite : IsGLB (g '' P) gStar)
    (hmethod : IsProjectedTrajectory g P proj α x s)
    (hα_nonneg : ∀ t : ℕ, 0 ≤ α t)
    (hbounded :
      ∀ ⦃y subg : Fin n → ℝ⦄,
        y ∈ P →
          ReasLib.Analysis.Convex.is_subgradient_on g P y subg →
            coordNorm subg ≤ S)
    (hα_tendsto_zero : Filter.Tendsto α Filter.atTop (nhds 0))
    (hα_sum_diverges :
      Filter.Tendsto
        (fun k : ℕ ↦ (Finset.range (k + 1)).sum α)
        Filter.atTop
        Filter.atTop) :
    Filter.Tendsto
      (fun t : ℕ ↦ best_achieved_function_value g x t)
      Filter.atTop
      (nhds gStar) := by
  -- The lower bound `gStar ≤ g_best^t` holds at every stage because every iterate stays feasible.
  have hlower :
      ∀ t : ℕ, gStar ≤ best_achieved_function_value g x t := by
    intro t
    rw [best_achieved_function_value_eq_inf']
    exact Finset.le_inf' (s := Finset.range (t + 1)) (f := fun k ↦ g (x k)) (by simp)
      (fun k hk ↦ hfinite.1 ⟨x k, hmethod.mem k, rfl⟩)
  have hratio :=
    prefix_sq_sum_div_sum_tendsto_zero α hα_nonneg hα_tendsto_zero hα_sum_diverges
  refine Metric.tendsto_atTop.2 ?_
  intro ε hε
  -- Choose a feasible comparison point whose objective value is within `ε / 2` of `gStar`.
  rcases existsFeasible_lt_add_of_isGLB g P hfinite (show 0 < ε / 2 by positivity) with
    ⟨y, hy, hylt⟩
  let D0 : ℝ := coordDist (x 0) y ^ 2
  let δ : ℝ := ε / (2 * ((S : ℝ) ^ 2 + 1))
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  rcases (Metric.tendsto_atTop.1 hratio) δ hδ with ⟨Nratio, hNratio⟩
  obtain ⟨Nsum, hNsum⟩ :
      ∃ Nsum, ∀ n ≥ Nsum, max 1 (2 * D0 / ε) ≤ (Finset.range (n + 1)).sum α := by
    simpa [Filter.eventually_atTop, D0] using
      (Filter.tendsto_atTop.1 hα_sum_diverges (max 1 (2 * D0 / ε)))
  refine ⟨max Nratio Nsum, ?_⟩
  intro n hn
  have hnratio : Nratio ≤ n := le_trans (Nat.le_max_left _ _) hn
  have hnsum : Nsum ≤ n := le_trans (Nat.le_max_right _ _) hn
  let sumAlpha : ℝ := (Finset.range (n + 1)).sum α
  let sumSquare : ℝ := (Finset.range (n + 1)).sum (fun t ↦ α t ^ 2)
  let ratio : ℝ := sumSquare / sumAlpha
  have hsumLower : max 1 (2 * D0 / ε) ≤ sumAlpha := hNsum n hnsum
  have hsumPos : 0 < sumAlpha := by
    have hsumPos1 : 1 ≤ sumAlpha := le_trans (le_max_left _ _) hsumLower
    exact lt_of_lt_of_le zero_lt_one hsumPos1
  have hratioNonneg : 0 ≤ ratio := by
    dsimp [ratio, sumSquare, sumAlpha]
    exact div_nonneg (Finset.sum_nonneg fun t _ ↦ sq_nonneg (α t)) hsumPos.le
  have hratioLt : ratio < δ := by
    have hratioDist := hNratio n hnratio
    change dist ratio 0 < δ at hratioDist
    rw [Real.dist_eq] at hratioDist
    simpa [abs_of_nonneg hratioNonneg] using hratioDist
  have hmaster :=
    bestValue_weightedGap_le g P proj α x s S hmethod hα_nonneg hbounded hy n
  have hgap :
      best_achieved_function_value g x n - g y ≤
        D0 / (2 * sumAlpha) + (S : ℝ) ^ 2 / 2 * ratio := by
    have hdiv :
        best_achieved_function_value g x n - g y ≤
          (D0 + (S : ℝ) ^ 2 * sumSquare) / (2 * sumAlpha) := by
      refine (le_div_iff₀ (by positivity : 0 < 2 * sumAlpha)).2 ?_
      simpa [D0, sumSquare, sumAlpha, mul_comm, mul_left_comm, mul_assoc] using hmaster
    calc
      best_achieved_function_value g x n - g y
          ≤ (D0 + (S : ℝ) ^ 2 * sumSquare) / (2 * sumAlpha) := hdiv
      _ = D0 / (2 * sumAlpha) + (S : ℝ) ^ 2 / 2 * ratio := by
            dsimp [ratio]
            field_simp [hsumPos.ne']
  have hDtermLe :
      D0 / (2 * sumAlpha) ≤ ε / 4 := by
    have hLower2 : 2 * D0 / ε ≤ sumAlpha := le_trans (le_max_right _ _) hsumLower
    have hScaled := mul_le_mul_of_nonneg_left hLower2 (show 0 ≤ ε / 2 by positivity)
    field_simp [hε.ne'] at hScaled
    have hD0Le : D0 ≤ (ε / 2) * sumAlpha := by
      nlinarith [hScaled]
    have hD0Div : D0 / sumAlpha ≤ ε / 2 := by
      exact (div_le_iff₀ hsumPos).2 hD0Le
    calc
      D0 / (2 * sumAlpha) = (D0 / sumAlpha) / 2 := by
        field_simp [hsumPos.ne']
      _ ≤ (ε / 2) / 2 := by
        exact div_le_div_of_nonneg_right hD0Div (by positivity)
      _ = ε / 4 := by ring
  have hStermLe :
      (S : ℝ) ^ 2 / 2 * ratio ≤ ε / 4 := by
    have hratioLe : ratio ≤ δ := hratioLt.le
    have hmul :
        (S : ℝ) ^ 2 / 2 * ratio ≤ (S : ℝ) ^ 2 / 2 * δ := by
      exact mul_le_mul_of_nonneg_left hratioLe (by positivity)
    have hmul' :
        (S : ℝ) ^ 2 / 2 * δ ≤ ε / 4 := by
      dsimp [δ]
      have hden : 0 < 2 * ((S : ℝ) ^ 2 + 1) := by positivity
      field_simp [hden.ne']
      nlinarith [sq_nonneg (S : ℝ), hε]
    exact hmul.trans hmul'
  have hupper :
      best_achieved_function_value g x n < gStar + ε := by
    have hgapLe : best_achieved_function_value g x n - g y ≤ ε / 2 := by
      nlinarith [hgap, hDtermLe, hStermLe]
    nlinarith [hgapLe, hylt]
  -- Combine the global lower bound with the eventual upper bound.
  -- This turns the one-sided estimate into a distance bound around `gStar`.
  have hdist :
      dist (best_achieved_function_value g x n) gStar < ε := by
    have hnonneg : 0 ≤ best_achieved_function_value g x n - gStar := sub_nonneg.mpr (hlower n)
    have hsub : best_achieved_function_value g x n - gStar < ε := by
      nlinarith [hupper]
    simpa [Real.dist_eq, abs_of_nonneg hnonneg] using hsub
  exact hdist

end ReasLib.Optimization.Subgradient
