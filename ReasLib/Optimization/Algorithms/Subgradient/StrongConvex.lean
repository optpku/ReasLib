/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.Subgradient.ErgodicWeights
public import ReasLib.Optimization.Algorithms.Subgradient.Projected
public import ReasLib.Optimization.BestValue
public import ReasLib.Optimization.Problems.ConstrainedProblem
public import ReasLib.Analysis.Convex.SubgradientNormBound
public import Mathlib.Analysis.Convex.Strong
import ReasLib.Analysis.Convex.StrongConvexity.Euclidean
import ReasLib.Optimization.Algorithms.Subgradient.FundamentalInequality
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Projected subgradient rates for strongly convex objectives

For strong convexity modulus `σ > 0` and step size `2 / (σ (n + 1))`,
the best iterate and the average weighted linearly by iterate index both
have objective gaps bounded by `2 L_f² / (σ (k + 1))`, where `L_f` bounds
the subgradient norms. Quadratic growth gives corresponding bounds on the
distance to a minimizer. The module also gives iteration counts sufficient
for a prescribed objective accuracy.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 8.
-/

@[expose] public section

universe u

open InnerProductSpace (toDualMap)
open scoped BigOperators ProjectedSubgradientErgodicNotation

noncomputable section

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → EReal} {C XStar : Set E} {fOpt σ : ℝ}
variable (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
variable (h_bound : SubgradientNormBoundOn f C)
variable (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C)

/-- The feasible iterates of the projected subgradient recursion. -/
private abbrev iterate : ℕ → C :=
  projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
    h_problem.feasible_convex g t x0

/-- The projected subgradient iterates viewed in the ambient space. -/
private abbrev ambientIterate : ℕ → E :=
  projected_subgradient_method_iterate C h_problem.feasible_nonempty h_problem.feasible_closed
    h_problem.feasible_convex g t x0

/-- The weighted average iterate `x^(k)` used in the ergodic part of the strongly convex
projected-subgradient rate. -/
def projected_subgradient_strongly_convex_average_iterate
    (h_problem : IsConstrainedConvexProblem f C XStar fOpt)
    (g : ℕ → C → E) (t : ℕ → ℝ) (x0 : C) (k : ℕ) : E :=
  let x :=
    projected_subgradient_method C h_problem.feasible_nonempty h_problem.feasible_closed
      h_problem.feasible_convex g t x0
  Finset.sum (Finset.range (k + 1)) fun n ↦
    projected_subgradient_strongly_convex_average_weight k n • (x n : E)

/-- The projected subgradient iterates averaged with the linear ergodic weights. -/
private abbrev averageIterate : ℕ → E :=
  projected_subgradient_strongly_convex_average_iterate h_problem g t x0

-- Proof sketch: unfold `projected_subgradient_strongly_convex_average_iterate`; evaluation at
-- `k` is definitionally the finite weighted sum of the iterates `x^0, …, x^k`.
/-- Evaluating the strongly convex averaged iterate at `k` gives the weighted sum
`∑_{n=0}^k α_n^k x^n` with the canonical weights
`projected_subgradient_strongly_convex_average_weight k n`. -/
theorem projected_subgradient_strongly_convex_average_iterate_eq_sum
    (k : ℕ) :
    projected_subgradient_strongly_convex_average_iterate h_problem g t x0 k =
      Finset.sum (Finset.range (k + 1)) fun n ↦
        α[k](n) • projected_subgradient_method_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex g t x0 n := by
  rfl

-- Proof sketch: unfold `projected_subgradient_strongly_convex_average_iterate`; for `k = 0`, the
-- range consists only of `0`, and `projected_subgradient_strongly_convex_average_weight_zero`
-- makes the unique coefficient equal to `1`.
/-- The strongly convex weighted average at `k = 0` is the initial projected iterate `x^0`. -/
theorem projected_subgradient_strongly_convex_average_iterate_zero :
    projected_subgradient_strongly_convex_average_iterate h_problem g t x0 0 =
      projected_subgradient_method_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t x0 0 := by
  -- Only the index `0` appears in the degenerate average, with coefficient `1`.
  rw [projected_subgradient_strongly_convex_average_iterate_eq_sum]
  simp

/-- The strongly convex weighted average at index `1` is the first projected subgradient
iterate in the ambient space. The weights at indices `0` and `1` are `0` and `1`. -/
lemma stronglyConvexAverageIterateOne :
    projected_subgradient_strongly_convex_average_iterate h_problem g t x0 1 =
      projected_subgradient_method_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t x0 1 := by
  -- Rewrite the first average as the explicit two-term weighted sum.
  rw [projected_subgradient_strongly_convex_average_iterate_eq_sum
    (h_problem := h_problem) (g := g) (t := t) (x0 := x0) (k := 1)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  -- The weight at `0` vanishes and the weight at `1` is exactly `1`.
  simp [projected_subgradient_strongly_convex_average_weight_eq_of_pos
    (k := 1) (Nat.succ_pos 0)]
  norm_num

/-- For every horizon `k`, the strongly convex weighted average at `k + 1` is
`k / (k + 2)` times the average at `k` plus `2 / (k + 2)` times the ambient
projected subgradient iterate at `k + 1`. -/
theorem projected_subgradient_strongly_convex_average_iterate_succ (k : ℕ) :
    projected_subgradient_strongly_convex_average_iterate h_problem g t x0 (k + 1) =
      ((k : ℝ) / (k + 2 : ℝ)) •
        projected_subgradient_strongly_convex_average_iterate h_problem g t x0 k +
      ((2 : ℝ) / (k + 2 : ℝ)) •
        projected_subgradient_method_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex g t x0 (k + 1) := by
  by_cases hk0 : k = 0
  · subst hk0
    -- The degenerate average `x^(0)` is `x̄[0]`, and the first weighted average is `x̄[1]`.
    rw [projected_subgradient_strongly_convex_average_iterate_zero
      (h_problem := h_problem) (g := g) (t := t) (x0 := x0)]
    rw [stronglyConvexAverageIterateOne
      (h_problem := h_problem) (g := g) (t := t) (x0 := x0)]
    simp
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    -- Rewrite both averages as weighted finite sums.
    rw [projected_subgradient_strongly_convex_average_iterate_eq_sum
      (h_problem := h_problem) (g := g) (t := t) (x0 := x0) (k := k + 1)]
    rw [projected_subgradient_strongly_convex_average_iterate_eq_sum
      (h_problem := h_problem) (g := g) (t := t) (x0 := x0) (k := k)]
    -- Split off the new terminal iterate and rewrite the old prefix by the previous weights.
    rw [Finset.sum_range_succ]
    calc
      Finset.sum (Finset.range (k + 1)) (fun n ↦ α[k + 1](n) • ambientIterate h_problem g t x0 n) +
          α[k + 1](k + 1) • ambientIterate h_problem g t x0 (k + 1)
          =
            Finset.sum (Finset.range (k + 1))
              (fun n ↦ (((k : ℝ) / (k + 2 : ℝ)) * α[k](n)) • ambientIterate h_problem g t x0 n) +
              α[k + 1](k + 1) • ambientIterate h_problem g t x0 (k + 1) := by
                congr 1
                refine Finset.sum_congr rfl ?_
                intro n hn
                rw [stronglyConvexAverageWeightSuccPrefix
                  (k := k) (n := n) hk_pos hn]
      _ =
          Finset.sum (Finset.range (k + 1))
            (fun n ↦ ((k : ℝ) / (k + 2 : ℝ)) •
              (α[k](n) • ambientIterate h_problem g t x0 n)) +
            α[k + 1](k + 1) • ambientIterate h_problem g t x0 (k + 1) := by
              congr 1
              refine Finset.sum_congr rfl ?_
              intro n hn
              simp [smul_smul]
      _ =
          ((k : ℝ) / (k + 2 : ℝ)) •
            Finset.sum (Finset.range (k + 1)) (fun n ↦ α[k](n) • ambientIterate h_problem g t x0 n) +
            α[k + 1](k + 1) • ambientIterate h_problem g t x0 (k + 1) := by
              rw [← Finset.smul_sum]
      _ =
          ((k : ℝ) / (k + 2 : ℝ)) •
            Finset.sum (Finset.range (k + 1)) (fun n ↦ α[k](n) • ambientIterate h_problem g t x0 n) +
            ((2 : ℝ) / (k + 2 : ℝ)) • ambientIterate h_problem g t x0 (k + 1) := by
              rw [stronglyConvexAverageWeightSuccLast (k := k)]

-- Convert the chosen subgradient to its Euclidean representation, apply quadratic support
-- at `xStar`, and rewrite the extended-real inequality as a real objective gap.
/-- Strong convexity upgrades the iterate-level subgradient gap estimate
by the quadratic term `(σ / 2) ‖x^n - xStar‖²`. -/
private lemma stronglyConvexGapAddQuadratic_le_inner_at_iterate
    (h_strong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (hσ : 0 < σ)
    (h_subgrad :
      ∀ n, toDualMap ℝ E (g n (iterate h_problem g t x0 n)) ∈ strongDualSubdifferential f (ambientIterate h_problem g t x0 n))
    {xStar : E} (hxStar : xStar ∈ XStar) (n : ℕ) :
    ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt) + (σ / 2) * ‖(ambientIterate h_problem g t x0 n) - xStar‖ ^ (2 : ℕ) ≤
      inner ℝ (g n (iterate h_problem g t x0 n)) ((ambientIterate h_problem g t x0 n) - xStar) := by
  -- Convert the optimal point and the current iterate into effective-domain points.
  have hxStar_data : xStar ∈ C ∧ IsMinOn f C xStar := by
    simpa [h_problem.optimal_set_eq] using hxStar
  have hxStar_dom : xStar ∈ effective_domain f := by
    exact interior_subset (h_problem.feasible_subset_interior_effective_domain hxStar_data.1)
  have hxn_dom : (ambientIterate h_problem g t x0 n) ∈ effective_domain f := by
    exact interior_subset (h_problem.feasible_subset_interior_effective_domain (iterate h_problem g t x0 n).property)
  have hxStar_top : f xStar ≠ ⊤ := ne_of_lt hxStar_dom
  have hxStar_bot : f xStar ≠ ⊥ := h_problem.ne_bot xStar
  have hxn_top : f (ambientIterate h_problem g t x0 n) ≠ ⊤ := ne_of_lt hxn_dom
  have hxn_bot : f (ambientIterate h_problem g t x0 n) ≠ ⊥ := h_problem.ne_bot (ambientIterate h_problem g t x0 n)
  have hsub_euclidean : g n (iterate h_problem g t x0 n) ∈ euclideanSubdifferential f (ambientIterate h_problem g t x0 n) := by
    rw [mem_euclideanSubdifferential_iff]
    simpa using h_subgrad n
  have hquadratic :=
    Euclidean.quadraticLowerBound_of_strongConvexOn
      hσ (fun z ↦ h_problem.ne_bot z) h_strong (ambientIterate h_problem g t x0 n) (g n (iterate h_problem g t x0 n)) hsub_euclidean xStar hxStar_dom
  have hquadraticE :
      (((f (ambientIterate h_problem g t x0 n)).toReal +
            (inner ℝ (g n (iterate h_problem g t x0 n)) (xStar - (ambientIterate h_problem g t x0 n)) +
              (σ / 2) * ‖(ambientIterate h_problem g t x0 n) - xStar‖ ^ (2 : ℕ)) : ℝ) : EReal) ≤
        (((f xStar).toReal : ℝ) : EReal) := by
    rw [ge_iff_le] at hquadratic
    simpa [EReal.coe_toReal hxn_top hxn_bot, EReal.coe_toReal hxStar_top hxStar_bot,
      EReal.coe_add, add_assoc, norm_sub_rev] using hquadratic
  have hquadraticReal :
      (f (ambientIterate h_problem g t x0 n)).toReal +
          (inner ℝ (g n (iterate h_problem g t x0 n)) (xStar - (ambientIterate h_problem g t x0 n)) +
            (σ / 2) * ‖(ambientIterate h_problem g t x0 n) - xStar‖ ^ (2 : ℕ)) ≤
        (f xStar).toReal := by
    exact_mod_cast hquadraticE
  have hinner_neg :
      inner ℝ (g n (iterate h_problem g t x0 n)) (xStar - (ambientIterate h_problem g t x0 n)) =
        -inner ℝ (g n (iterate h_problem g t x0 n)) ((ambientIterate h_problem g t x0 n) - xStar) := by
    rw [show xStar - (ambientIterate h_problem g t x0 n) = -((ambientIterate h_problem g t x0 n) - xStar) by abel, inner_neg_right]
  -- Rewrite the optimal-point value as `fOpt` and rearrange the support inequality.
  rw [optimal_point_toReal_eq_fOpt h_problem hxStar] at hquadraticReal
  rw [hinner_neg] at hquadraticReal
  linarith

-- Proof sketch: replay the metric-projection expansion, but keep the stronger
-- strong-convexity support estimate all the way to the final division by `2 * t_n`.
/-- With any positive stepsize, one projected
subgradient step yields the generic strongly-convex one-step gap inequality with coefficients
`(1 / (2 t_n) - σ / 2)` and `1 / (2 t_n)`. -/
private lemma stronglyConvexOneStepGap_le_beforeStepsizeSubstitution
    (h_strong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (hσ : 0 < σ)
    (h_subgrad :
      ∀ n, toDualMap ℝ E (g n (iterate h_problem g t x0 n)) ∈ strongDualSubdifferential f (ambientIterate h_problem g t x0 n))
    {xStar : E} (hxStar : xStar ∈ XStar) (n : ℕ) (ht_pos : 0 < t n) :
    ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt) ≤
      ((1 / (2 * t n)) - σ / 2) * ‖(ambientIterate h_problem g t x0 n) - xStar‖ ^ (2 : ℕ) -
        (1 / (2 * t n)) * ‖(ambientIterate h_problem g t x0 (n + 1)) - xStar‖ ^ (2 : ℕ) +
        (t n / 2) * h_bound.L_f ^ (2 : ℕ) := by
  have hxStar_data : xStar ∈ C ∧ IsMinOn f C xStar := by
    simpa [h_problem.optimal_set_eq] using hxStar
  have hxkp1 :
      (ambientIterate h_problem g t x0 (n + 1)) =
        metricProjection C h_problem.feasible_nonempty h_problem.feasible_closed
          h_problem.feasible_convex ((ambientIterate h_problem g t x0 n) - t n • g n (iterate h_problem g t x0 n)) := by
    simpa using
      projected_subgradient_method_iterate_succ C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t x0 n
  have hxStar_proj :
      (metricProjection C h_problem.feasible_nonempty h_problem.feasible_closed
        h_problem.feasible_convex xStar : E) = xStar := by
    simpa [projectionPoint] using
      projectionPoint_eq_self_of_mem C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex hxStar_data.1
  have hdist :
      ‖(ambientIterate h_problem g t x0 (n + 1)) - xStar‖ ≤ ‖((ambientIterate h_problem g t x0 n) - t n • g n (iterate h_problem g t x0 n)) - xStar‖ := by
    simpa [hxkp1, hxStar_proj, dist_eq_norm] using
      LipschitzWith.dist_le_mul
        (metricProjection_nonexpansive C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex)
        ((ambientIterate h_problem g t x0 n) - t n • g n (iterate h_problem g t x0 n)) xStar
  have hsq :
      ‖(ambientIterate h_problem g t x0 (n + 1)) - xStar‖ ^ (2 : ℕ) ≤ ‖((ambientIterate h_problem g t x0 n) - t n • g n (iterate h_problem g t x0 n)) - xStar‖ ^ (2 : ℕ) := by
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact hdist
  have hgap_quad_le_inner :
      ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt) + (σ / 2) * ‖(ambientIterate h_problem g t x0 n) - xStar‖ ^ (2 : ℕ) ≤
        inner ℝ ((ambientIterate h_problem g t x0 n) - xStar) (g n (iterate h_problem g t x0 n)) := by
    simpa [real_inner_comm] using
      stronglyConvexGapAddQuadratic_le_inner_at_iterate
        (h_problem := h_problem) (g := g) (t := t) (x0 := x0)
        h_strong hσ h_subgrad hxStar n
  have hexpand :
      ‖((ambientIterate h_problem g t x0 n) - t n • g n (iterate h_problem g t x0 n)) - xStar‖ ^ (2 : ℕ) =
        ‖(ambientIterate h_problem g t x0 n) - xStar‖ ^ (2 : ℕ) -
          2 * t n * inner ℝ ((ambientIterate h_problem g t x0 n) - xStar) (g n (iterate h_problem g t x0 n)) +
            (t n) ^ (2 : ℕ) * ‖g n (iterate h_problem g t x0 n)‖ ^ (2 : ℕ) := by
    have hrewrite :
        ((ambientIterate h_problem g t x0 n) - t n • g n (iterate h_problem g t x0 n)) - xStar = ((ambientIterate h_problem g t x0 n) - xStar) - t n • g n (iterate h_problem g t x0 n) := by
      abel
    rw [hrewrite, norm_sub_sq_real]
    rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_pos.le]
    ring
  have hgrad_norm :
      ‖g n (iterate h_problem g t x0 n)‖ ≤ h_bound.L_f := by
    simpa using h_bound.norm_le (x := (ambientIterate h_problem g t x0 n)) ((iterate h_problem g t x0 n).property) (h_subgrad n)
  have hgrad_sq :
      ‖g n (iterate h_problem g t x0 n)‖ ^ (2 : ℕ) ≤ h_bound.L_f ^ (2 : ℕ) := by
    nlinarith [hgrad_norm, norm_nonneg (g n (iterate h_problem g t x0 n)), sq_nonneg h_bound.L_f]
  have hstep :
      ‖((ambientIterate h_problem g t x0 n) - t n • g n (iterate h_problem g t x0 n)) - xStar‖ ^ (2 : ℕ) ≤
        (1 - σ * t n) * ‖(ambientIterate h_problem g t x0 n) - xStar‖ ^ (2 : ℕ) -
          2 * t n * ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt) +
            (t n) ^ (2 : ℕ) * h_bound.L_f ^ (2 : ℕ) := by
    rw [hexpand]
    nlinarith
  have hmain :
      ‖(ambientIterate h_problem g t x0 (n + 1)) - xStar‖ ^ (2 : ℕ) ≤
        (1 - σ * t n) * ‖(ambientIterate h_problem g t x0 n) - xStar‖ ^ (2 : ℕ) -
          2 * t n * ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt) +
            (t n) ^ (2 : ℕ) * h_bound.L_f ^ (2 : ℕ) :=
    hsq.trans hstep
  have hscale :
      (2 * t n) *
          (((1 / (2 * t n)) - σ / 2) * ‖(ambientIterate h_problem g t x0 n) - xStar‖ ^ (2 : ℕ) -
            (1 / (2 * t n)) * ‖(ambientIterate h_problem g t x0 (n + 1)) - xStar‖ ^ (2 : ℕ) +
            (t n / 2) * h_bound.L_f ^ (2 : ℕ)) =
        (1 - σ * t n) * ‖(ambientIterate h_problem g t x0 n) - xStar‖ ^ (2 : ℕ) -
          ‖(ambientIterate h_problem g t x0 (n + 1)) - xStar‖ ^ (2 : ℕ) +
            (t n) ^ (2 : ℕ) * h_bound.L_f ^ (2 : ℕ) := by
    field_simp [ht_pos.ne']
  have hmul :
      (2 * t n) * ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt) ≤
        (2 * t n) *
          (((1 / (2 * t n)) - σ / 2) * ‖(ambientIterate h_problem g t x0 n) - xStar‖ ^ (2 : ℕ) -
            (1 / (2 * t n)) * ‖(ambientIterate h_problem g t x0 (n + 1)) - xStar‖ ^ (2 : ℕ) +
            (t n / 2) * h_bound.L_f ^ (2 : ℕ)) := by
    rw [hscale]
    nlinarith
  have h2t_pos : 0 < 2 * t n := by
    positivity
  nlinarith

-- Proof sketch: repeat the projection-expansion argument from Lemma 8.11, but replace the plain
-- subgradient gap estimate by the stronger helper above and then specialize the explicit
-- stepsizes `t_n = 2 / (σ (n + 1))`.
/-- After substituting the strongly convex stepsize rule, one projected
subgradient step has the telescoping-ready form from the weighted gap estimate. -/
private lemma stronglyConvexStepsize_gap_le_rearranged
    (h_strong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (hσ : 0 < σ)
    (h_subgrad :
      ∀ n, toDualMap ℝ E (g n (iterate h_problem g t x0 n)) ∈ strongDualSubdifferential f (ambientIterate h_problem g t x0 n))
    (h_stepsize : ∀ n, t n = 2 / (σ * (n + 1 : ℝ)))
    {xStar : E} (hxStar : xStar ∈ XStar) (n : ℕ) :
    ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt) ≤
      (σ * ((n : ℝ) - 1) / 4) * ‖(ambientIterate h_problem g t x0 n) - xStar‖ ^ (2 : ℕ) -
        (σ * ((n : ℝ) + 1) / 4) * ‖(ambientIterate h_problem g t x0 (n + 1)) - xStar‖ ^ (2 : ℕ) +
        h_bound.L_f ^ (2 : ℕ) / (σ * (n + 1 : ℝ)) := by
  have ht_pos : 0 < t n := by
    rw [h_stepsize]
    positivity
  have hbase :=
    stronglyConvexOneStepGap_le_beforeStepsizeSubstitution
      (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
      h_strong hσ h_subgrad hxStar n ht_pos
  have hInv :
      1 / (2 * t n) = σ * (n + 1 : ℝ) / 4 := by
    rw [h_stepsize]
    field_simp [hσ.ne']
    ring
  have hCoeff :
      (1 / (2 * t n)) - σ / 2 = σ * ((n : ℝ) - 1) / 4 := by
    rw [hInv]
    ring
  have hLast :
      (t n / 2) * h_bound.L_f ^ (2 : ℕ) =
        h_bound.L_f ^ (2 : ℕ) / (σ * (n + 1 : ℝ)) := by
    rw [h_stepsize]
    field_simp [hσ.ne']
  calc
    ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt) ≤
        ((1 / (2 * t n)) - σ / 2) * ‖(ambientIterate h_problem g t x0 n) - xStar‖ ^ (2 : ℕ) -
          (1 / (2 * t n)) * ‖(ambientIterate h_problem g t x0 (n + 1)) - xStar‖ ^ (2 : ℕ) +
            (t n / 2) * h_bound.L_f ^ (2 : ℕ) :=
      hbase
    _ =
        (σ * ((n : ℝ) - 1) / 4) * ‖(ambientIterate h_problem g t x0 n) - xStar‖ ^ (2 : ℕ) -
          (σ * ((n : ℝ) + 1) / 4) * ‖(ambientIterate h_problem g t x0 (n + 1)) - xStar‖ ^ (2 : ℕ) +
            h_bound.L_f ^ (2 : ℕ) / (σ * (n + 1 : ℝ)) := by
              rw [hCoeff, hInv, hLast]

-- Proof sketch: evaluate the shifted quadratic-coefficient sum by induction; each new term
-- cancels the previous boundary term and leaves only the final negative remainder.
/-- The weighted squared-distance contributions telescope to the single
terminal remainder `-(σ k (k + 1) / 4) d_{k+1}`. -/
private lemma stronglyConvexWeightedDistanceTelescope
    (d : ℕ → ℝ) (k : ℕ) :
    Finset.sum (Finset.range (k + 1))
        (fun n ↦
          (σ * (n : ℝ) * ((n : ℝ) - 1) / 4) * d n -
            (σ * (n : ℝ) * ((n : ℝ) + 1) / 4) * d (n + 1)) =
      -(σ * (k : ℝ) * (k + 1 : ℝ) / 4) * d (k + 1) := by
  induction k with
  | zero =>
      norm_num
  | succ k hk =>
      rw [Finset.sum_range_succ, hk]
      simp [Nat.cast_add, Nat.cast_one, add_assoc]
      ring

-- Proof sketch: evaluate the arithmetic progression sum directly in `ℝ` so later rate proofs can
-- use the closed form `∑_{n=0}^k n = k (k + 1) / 2` without repeated cast normalization.
/-- The real-valued prefix sum of the integers `0, …, k` is
`k (k + 1) / 2`. -/
private theorem sumRangeNatCast (k : ℕ) :
    Finset.sum (Finset.range (k + 1)) (fun n ↦ (n : ℝ)) =
      (k : ℝ) * (k + 1) / 2 := by
  induction k with
  | zero =>
      norm_num
  | succ k hk =>
      rw [Finset.sum_range_succ, hk]
      have hpoly :
          (k : ℝ) * (k + 1) / 2 + (k + 1 : ℝ) =
            ((k + 1 : ℝ) * ((k + 1 : ℝ) + 1) / 2) := by
        ring
      simpa [Nat.cast_add, Nat.cast_one, add_comm, add_left_comm, add_assoc] using hpoly

-- Proof sketch: induct on `k`; the step adds the final term `(k + 1) / (k + 2)`, which is at
-- most `1`, so the whole prefix sum stays below `k + 1`.
/-- The harmonic-type prefix sum `∑_{n=0}^k n / (n + 1)` is bounded by
`k`. -/
private theorem sumNatDivSucc_le (k : ℕ) :
    Finset.sum (Finset.range (k + 1)) (fun n ↦ (n : ℝ) / (n + 1 : ℝ)) ≤ k := by
  induction k with
  | zero =>
      norm_num
  | succ k hk =>
      rw [Finset.sum_range_succ]
      have hfrac :
          ((k + 1 : ℝ) / ((k + 1 : ℝ) + 1)) ≤ 1 := by
        have hden : 0 < ((k + 1 : ℝ) + 1) := by positivity
        exact (div_le_iff₀ hden).2 (by nlinarith)
      have hmain :
          Finset.sum (Finset.range (k + 1)) (fun n ↦ (n : ℝ) / (n + 1 : ℝ)) +
              ((k + 1 : ℝ) / ((k + 1 : ℝ) + 1)) ≤
            (k + 1 : ℝ) := by
        nlinarith [hk, hfrac]
      simpa [Nat.cast_add, Nat.cast_one] using hmain

-- Proof sketch: multiply the one-step inequality by `n` and sum over the prefix. The positive
-- and negative squared-distance terms telescope exactly, leaving only the final negative tail and
-- the prefix sum of the harmonic-type remainder terms.
/-- Summing the weighted one-step inequalities yields the
prefix estimate for `∑_{n=0}^k n (f(x^n) - fOpt)`. -/
private lemma stronglyConvexStepsize_weightedGap_prefix_sum_le
    (h_strong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (hσ : 0 < σ)
    (h_subgrad :
      ∀ n, toDualMap ℝ E (g n (iterate h_problem g t x0 n)) ∈ strongDualSubdifferential f (ambientIterate h_problem g t x0 n))
    (h_stepsize : ∀ n, t n = 2 / (σ * (n + 1 : ℝ)))
    {xStar : E} (hxStar : xStar ∈ XStar) (k : ℕ) :
    Finset.sum (Finset.range (k + 1))
        (fun n ↦ (n : ℝ) * ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt)) ≤
      h_bound.L_f ^ (2 : ℕ) * k / σ := by
  let d : ℕ → ℝ := fun n ↦ ‖(ambientIterate h_problem g t x0 n) - xStar‖ ^ (2 : ℕ)
  have hsum_le :
      Finset.sum (Finset.range (k + 1))
          (fun n ↦ (n : ℝ) * ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt)) ≤
        Finset.sum (Finset.range (k + 1))
          (fun n ↦
            (σ * (n : ℝ) * ((n : ℝ) - 1) / 4) * d n -
              (σ * (n : ℝ) * ((n : ℝ) + 1) / 4) * d (n + 1) +
              (n : ℝ) * (h_bound.L_f ^ (2 : ℕ) / (σ * (n + 1 : ℝ)))) := by
    refine Finset.sum_le_sum ?_
    intro n hn
    have hstep :=
      stronglyConvexStepsize_gap_le_rearranged
        (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
        h_strong hσ h_subgrad h_stepsize hxStar n
    have hmul :
        (n : ℝ) * (((f (ambientIterate h_problem g t x0 n)).toReal - fOpt)) ≤
          (n : ℝ) *
            ((σ * ((n : ℝ) - 1) / 4) * d n -
              (σ * ((n : ℝ) + 1) / 4) * d (n + 1) +
              h_bound.L_f ^ (2 : ℕ) / (σ * (n + 1 : ℝ))) := by
      exact mul_le_mul_of_nonneg_left hstep (by positivity)
    nlinarith
  have htele :
      Finset.sum (Finset.range (k + 1))
          (fun n ↦
            (σ * (n : ℝ) * ((n : ℝ) - 1) / 4) * d n -
              (σ * (n : ℝ) * ((n : ℝ) + 1) / 4) * d (n + 1)) =
        -(σ * (k : ℝ) * (k + 1 : ℝ) / 4) * d (k + 1) :=
    stronglyConvexWeightedDistanceTelescope (σ := σ) d k
  have hrem_eq :
      Finset.sum (Finset.range (k + 1))
          (fun n ↦ (n : ℝ) * (h_bound.L_f ^ (2 : ℕ) / (σ * (n + 1 : ℝ)))) =
        (h_bound.L_f ^ (2 : ℕ) / σ) *
          Finset.sum (Finset.range (k + 1)) (fun n ↦ (n : ℝ) / (n + 1 : ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro n hn
    field_simp [hσ.ne']
  have htail_nonpos :
      -(σ * (k : ℝ) * (k + 1 : ℝ) / 4) * d (k + 1) ≤ 0 := by
    have hd_nonneg : 0 ≤ d (k + 1) := by
      positivity
    have hcoeff_nonneg : 0 ≤ σ * (k : ℝ) * (k + 1 : ℝ) / 4 := by
      positivity
    have hprod_nonneg : 0 ≤ (σ * (k : ℝ) * (k + 1 : ℝ) / 4) * d (k + 1) := by
      exact mul_nonneg hcoeff_nonneg hd_nonneg
    simpa [neg_mul] using neg_nonpos.mpr hprod_nonneg
  have hrem_le :
      (h_bound.L_f ^ (2 : ℕ) / σ) *
          Finset.sum (Finset.range (k + 1)) (fun n ↦ (n : ℝ) / (n + 1 : ℝ)) ≤
        h_bound.L_f ^ (2 : ℕ) * k / σ := by
    have hconst_nonneg : 0 ≤ h_bound.L_f ^ (2 : ℕ) / σ := by
      positivity
    have hsum_div :=
      mul_le_mul_of_nonneg_left (sumNatDivSucc_le k) hconst_nonneg
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hsum_div
  calc
    Finset.sum (Finset.range (k + 1))
        (fun n ↦ (n : ℝ) * ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt))
        ≤
      Finset.sum (Finset.range (k + 1))
        (fun n ↦
          (σ * (n : ℝ) * ((n : ℝ) - 1) / 4) * d n -
            (σ * (n : ℝ) * ((n : ℝ) + 1) / 4) * d (n + 1) +
            (n : ℝ) * (h_bound.L_f ^ (2 : ℕ) / (σ * (n + 1 : ℝ)))) :=
      hsum_le
    _ =
      (Finset.sum (Finset.range (k + 1))
        (fun n ↦
          (σ * (n : ℝ) * ((n : ℝ) - 1) / 4) * d n -
            (σ * (n : ℝ) * ((n : ℝ) + 1) / 4) * d (n + 1))) +
        Finset.sum (Finset.range (k + 1))
          (fun n ↦ (n : ℝ) * (h_bound.L_f ^ (2 : ℕ) / (σ * (n + 1 : ℝ)))) := by
            rw [Finset.sum_add_distrib]
    _ =
      -(σ * (k : ℝ) * (k + 1 : ℝ) / 4) * d (k + 1) +
        (h_bound.L_f ^ (2 : ℕ) / σ) *
          Finset.sum (Finset.range (k + 1)) (fun n ↦ (n : ℝ) / (n + 1 : ℝ)) := by
            rw [htele, hrem_eq]
    _ ≤ h_bound.L_f ^ (2 : ℕ) * k / σ := by
      nlinarith [htail_nonpos, hrem_le]

-- Proof sketch: use strong convexity to sharpen the one-step estimate by the
-- quadratic growth term `(σ / 2) ‖x[n] - xStar‖²`, then substitute the stepsize
-- `t_n = 2 / (σ (n + 1))` and use the uniform norm bound `‖g_n‖ ≤ L_f`. Multiplying
-- by `n` and
-- summing from `0` to `k` telescopes the squared-distance terms and yields the prefix-best
-- objective gap estimate.
/-- For a constrained objective with strong convexity modulus `σ > 0` and subgradients bounded
by `L_f`, projected subgradient steps of size `2 / (σ (n + 1))` give a best objective gap
at most `2 L_f² / (σ (k + 1))` over the first `k + 1` iterates. -/
theorem projected_subgradient_best_value_gap_le_of_strongly_convex_stepsize
    (h_strong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (hσ : 0 < σ)
    (h_subgrad :
      ∀ n, toDualMap ℝ E
          (g n (projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex g t x0 n)) ∈
        strongDualSubdifferential f (projected_subgradient_method_iterate C
          h_problem.feasible_nonempty h_problem.feasible_closed h_problem.feasible_convex g t x0 n))
    (h_stepsize : ∀ n, t n = 2 / (σ * (n + 1 : ℝ)))
    {xStar : E} (hxStar : xStar ∈ XStar) (k : ℕ) :
    best_achieved_function_value (fun x : E ↦ (f x).toReal)
      (projected_subgradient_method_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t x0) k - fOpt ≤
      2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ)) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hbest0 :
        best_achieved_function_value (fun x : E ↦ (f x).toReal) (ambientIterate h_problem g t x0) 0 = (f (ambientIterate h_problem g t x0 0)).toReal := by
      unfold best_achieved_function_value
      simp
    have hgap0 :=
      stronglyConvexStepsize_gap_le_rearranged
        (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
        h_strong hσ h_subgrad h_stepsize hxStar 0
    -- At `k = 0`, the schedule-specific one-step inequality already bounds the initial gap.
    rw [hbest0]
    have hbase0 :
        (f (ambientIterate h_problem g t x0 0)).toReal - fOpt ≤
          2 * h_bound.L_f ^ (2 : ℕ) / (σ * (0 + 1 : ℝ)) := by
      have hfirst :
          (f (ambientIterate h_problem g t x0 0)).toReal - fOpt ≤ h_bound.L_f ^ (2 : ℕ) / (σ * (0 + 1 : ℝ)) := by
        nlinarith [hgap0, sq_nonneg ‖(ambientIterate h_problem g t x0 0) - xStar‖, sq_nonneg ‖(ambientIterate h_problem g t x0 1) - xStar‖]
      have hnonneg :
          0 ≤ h_bound.L_f ^ (2 : ℕ) / (σ * (0 + 1 : ℝ)) := by
        positivity
      have hsecond :
          h_bound.L_f ^ (2 : ℕ) / (σ * (0 + 1 : ℝ)) ≤
            2 * h_bound.L_f ^ (2 : ℕ) / (σ * (0 + 1 : ℝ)) := by
        calc
          h_bound.L_f ^ (2 : ℕ) / (σ * (0 + 1 : ℝ)) ≤
              h_bound.L_f ^ (2 : ℕ) / (σ * (0 + 1 : ℝ)) +
                h_bound.L_f ^ (2 : ℕ) / (σ * (0 + 1 : ℝ)) := by
                  linarith
          _ = 2 * h_bound.L_f ^ (2 : ℕ) / (σ * (0 + 1 : ℝ)) := by
                ring
      exact hfirst.trans hsecond
    simpa using hbase0
  · let bestGap : ℝ :=
      best_achieved_function_value (fun x : E ↦ (f x).toReal) (ambientIterate h_problem g t x0) k - fOpt
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hweighted :=
      stronglyConvexStepsize_weightedGap_prefix_sum_le
        (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
        h_strong hσ h_subgrad h_stepsize hxStar k
    have hbest_sum :
        (Finset.sum (Finset.range (k + 1)) fun n ↦ (n : ℝ)) * bestGap ≤
          Finset.sum (Finset.range (k + 1))
            (fun n ↦ (n : ℝ) * ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt)) := by
      calc
        (Finset.sum (Finset.range (k + 1)) fun n ↦ (n : ℝ)) * bestGap =
            Finset.sum (Finset.range (k + 1)) (fun n ↦ (n : ℝ) * bestGap) := by
              exact Finset.sum_mul (Finset.range (k + 1)) (fun n ↦ (n : ℝ)) bestGap
        _ ≤ Finset.sum (Finset.range (k + 1))
              (fun n ↦ (n : ℝ) * ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt)) := by
                refine Finset.sum_le_sum ?_
                intro n hn
                have hbest_le :
                    best_achieved_function_value (fun x : E ↦ (f x).toReal) (ambientIterate h_problem g t x0) k ≤
                      (f (ambientIterate h_problem g t x0 n)).toReal :=
                  best_achieved_function_value_le_objective_value
                    (fun x : E ↦ (f x).toReal) (ambientIterate h_problem g t x0) k n hn
                exact mul_le_mul_of_nonneg_left
                  (sub_le_sub_right hbest_le fOpt)
                  (by positivity)
    have hmain :
        ((k : ℝ) * (k + 1 : ℝ) / 2) * bestGap ≤ h_bound.L_f ^ (2 : ℕ) * k / σ := by
      rw [sumRangeNatCast] at hbest_sum
      exact hbest_sum.trans hweighted
    have hkR_pos : 0 < (k : ℝ) := by
      exact_mod_cast hk_pos
    have hcoeff_pos : 0 < (k : ℝ) * (k + 1 : ℝ) / 2 := by
      positivity
    have hmain' :
        bestGap * ((k : ℝ) * (k + 1 : ℝ) / 2) ≤ h_bound.L_f ^ (2 : ℕ) * k / σ := by
      simpa [mul_comm] using hmain
    have hratio :
        (h_bound.L_f ^ (2 : ℕ) * k / σ) / ((k : ℝ) * (k + 1 : ℝ) / 2) =
          2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ)) := by
      field_simp [hσ.ne', hkR_pos.ne']
    -- Divide by the positive weight sum `k (k + 1) / 2` to isolate the best gap.
    calc
      best_achieved_function_value (fun x : E ↦ (f x).toReal) (ambientIterate h_problem g t x0) k - fOpt = bestGap := by
        rfl
      _ ≤ (h_bound.L_f ^ (2 : ℕ) * k / σ) / ((k : ℝ) * (k + 1 : ℝ) / 2) :=
        (le_div_iff₀ hcoeff_pos).2 hmain'
      _ = 2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ)) := hratio

-- Proof sketch: first apply the best-value bound to the objective value of a prefix iterate attaining the
-- running minimum. Then use the quadratic growth estimate for the strongly convex constrained
-- objective `f + δ_C` at the optimal point `xStar` to convert the objective gap into the norm
-- bound `‖x[i] - xStar‖ ≤ 2 L_f / (σ √(k + 1))`.
/-- For a constrained objective with strong convexity modulus `σ > 0`, subgradients bounded by
`L_f` and projected subgradient steps of size `2 / (σ (n + 1))`, any iterate attaining the
best objective value in the first `k + 1` iterates lies within `2 L_f / (σ √(k + 1))`
of a constrained minimizer `xStar`. -/
theorem projected_subgradient_best_iterate_dist_le_of_strongly_convex_stepsize
    (h_strong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (hσ : 0 < σ)
    (h_subgrad :
      ∀ n, toDualMap ℝ E
          (g n (projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex g t x0 n)) ∈
        strongDualSubdifferential f (projected_subgradient_method_iterate C
          h_problem.feasible_nonempty h_problem.feasible_closed h_problem.feasible_convex g t x0 n))
    (h_stepsize : ∀ n, t n = 2 / (σ * (n + 1 : ℝ)))
    {xStar : E} (hxStar : xStar ∈ XStar) (k : ℕ) {i : ℕ} (hi : i ∈ Finset.range (k + 1))
    (hbest :
      (f (projected_subgradient_method_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex g t x0 i)).toReal =
        best_achieved_function_value (fun x : E ↦ (f x).toReal)
          (projected_subgradient_method_iterate C h_problem.feasible_nonempty
          h_problem.feasible_closed h_problem.feasible_convex g t x0) k) :
    ‖(projected_subgradient_method_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t x0 i) - xStar‖ ≤ 2 * h_bound.L_f / (σ * Real.sqrt (k + 1)) := by
  let _ := hi
  have hgap :
      (σ / 2) * ‖(ambientIterate h_problem g t x0 i) - xStar‖ ^ (2 : ℕ) ≤
        2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ)) := by
    calc
      (σ / 2) * ‖(ambientIterate h_problem g t x0 i) - xStar‖ ^ (2 : ℕ) ≤ (f (ambientIterate h_problem g t x0 i)).toReal - fOpt := by
        exact
          IsConstrainedConvexProblem.quadratic_growth
            (h_problem := h_problem) h_strong hσ hxStar (iterate h_problem g t x0 i).property
      _ = best_achieved_function_value (fun x : E ↦ (f x).toReal) (ambientIterate h_problem g t x0) k - fOpt := by
        rw [hbest]
      _ ≤ 2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ)) := by
        exact
          projected_subgradient_best_value_gap_le_of_strongly_convex_stepsize
            (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
            h_strong hσ h_subgrad h_stepsize hxStar k
  have hsq :
      ‖(ambientIterate h_problem g t x0 i) - xStar‖ ^ (2 : ℕ) ≤
        (2 * h_bound.L_f / (σ * Real.sqrt (k + 1))) ^ (2 : ℕ) := by
    have hdist_sq :
        ‖(ambientIterate h_problem g t x0 i) - xStar‖ ^ (2 : ℕ) ≤
          4 * h_bound.L_f ^ (2 : ℕ) / (σ ^ (2 : ℕ) * (k + 1 : ℝ)) := by
      have hsigma_half_pos : 0 < σ / 2 := by
        positivity
      have hgap' :
          ‖(ambientIterate h_problem g t x0 i) - xStar‖ ^ (2 : ℕ) * (σ / 2) ≤
            2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ)) := by
        simpa [mul_comm] using hgap
      have hdiv :
          ‖(ambientIterate h_problem g t x0 i) - xStar‖ ^ (2 : ℕ) ≤
            (2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ))) / (σ / 2) :=
        (le_div_iff₀ hsigma_half_pos).2 hgap'
      have hratio :
          (2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ))) / (σ / 2) =
            4 * h_bound.L_f ^ (2 : ℕ) / (σ ^ (2 : ℕ) * (k + 1 : ℝ)) := by
        field_simp [pow_two, hσ.ne']
        ring
      rw [hratio] at hdiv
      exact hdiv
    have hsqrt_sq : Real.sqrt ((k : ℝ) + 1) ^ (2 : ℕ) = (k : ℝ) + 1 := by
      exact Real.sq_sqrt (by positivity)
    have htarget_sq :
        (2 * h_bound.L_f / (σ * Real.sqrt (k + 1))) ^ (2 : ℕ) =
          4 * h_bound.L_f ^ (2 : ℕ) / (σ ^ (2 : ℕ) * (k + 1 : ℝ)) := by
      have hsqrt_ne : Real.sqrt ((k : ℝ) + 1) ≠ 0 := by
        positivity
      field_simp [pow_two, hσ.ne', hsqrt_ne]
      nlinarith [hsqrt_sq]
    rw [htarget_sq]
    exact hdist_sq
  have hright_nonneg : 0 ≤ 2 * h_bound.L_f / (σ * Real.sqrt (k + 1)) := by
    have hsqrt_pos : 0 < Real.sqrt ((k : ℝ) + 1) := by
      positivity
    have hden_pos : 0 < σ * Real.sqrt ((k : ℝ) + 1) := by
      positivity
    have hnum_nonneg : 0 ≤ 2 * h_bound.L_f := by
      nlinarith [h_bound.L_f_pos]
    exact div_nonneg hnum_nonneg hden_pos.le
  -- Convert the squared-distance estimate into the claimed norm bound.
  exact (sq_le_sq₀ (norm_nonneg _) hright_nonneg).mp hsq

-- Proof sketch: start from the weighted inequality obtained in the best-value proof, divide by
-- `k (k + 1) / 2`, and rewrite the normalized coefficients as
-- `projected_subgradient_strongly_convex_average_weight k n`. Jensen's inequality for the convex
-- restriction of `f` then yields the same `O(1 / k)` bound for the averaged iterate.
/-- For a constrained objective with strong convexity modulus `σ > 0`, subgradients bounded by
`L_f` and projected subgradient steps of size `2 / (σ (n + 1))`, the weighted average with
coefficients `2n / (k (k + 1))` for `k > 0` has objective gap at most
`2 L_f² / (σ (k + 1))`. At `k = 0` the average is the initial iterate. -/
theorem projected_subgradient_average_value_gap_le_of_strongly_convex_stepsize
    (h_strong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (hσ : 0 < σ)
    (h_subgrad :
      ∀ n, toDualMap ℝ E
          (g n (projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex g t x0 n)) ∈
        strongDualSubdifferential f (projected_subgradient_method_iterate C
          h_problem.feasible_nonempty h_problem.feasible_closed h_problem.feasible_convex g t x0 n))
    (h_stepsize : ∀ n, t n = 2 / (σ * (n + 1 : ℝ)))
    (k : ℕ) :
    (f (projected_subgradient_strongly_convex_average_iterate h_problem g t x0 k)).toReal - fOpt ≤
      2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ)) := by
  rcases h_problem.optimal_set_nonempty with ⟨xStar, hxStar⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hbest0 :
        best_achieved_function_value (fun x : E ↦ (f x).toReal) (ambientIterate h_problem g t x0) 0 = (f (ambientIterate h_problem g t x0 0)).toReal := by
      unfold best_achieved_function_value
      simp
    have hbase :
        best_achieved_function_value (fun x : E ↦ (f x).toReal) (ambientIterate h_problem g t x0) 0 - fOpt ≤
          2 * h_bound.L_f ^ (2 : ℕ) / (σ * (0 + 1 : ℝ)) := by
      simpa using
        projected_subgradient_best_value_gap_le_of_strongly_convex_stepsize
          (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
          h_strong hσ h_subgrad h_stepsize hxStar 0
    -- The degenerate average is exactly the initial iterate, so the best-value bound applies directly.
    rw [hbest0] at hbase
    simpa [projected_subgradient_strongly_convex_average_iterate_zero] using hbase
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    rcases projected_subgradient_strongly_convex_average_weights_form_simplex
      (k := k) hk_pos with ⟨hnonneg, hsum⟩
    have hweighted :=
      stronglyConvexStepsize_weightedGap_prefix_sum_le
        (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
        h_strong hσ h_subgrad h_stepsize hxStar k
    have hweighted_avg :
        Finset.sum (Finset.range (k + 1))
            (fun n ↦ α[k](n) * ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt)) ≤
          2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ)) := by
      have hkR_pos : 0 < (k : ℝ) := by
        exact_mod_cast hk_pos
      have hrewrite :
          Finset.sum (Finset.range (k + 1))
              (fun n ↦ α[k](n) * ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt)) =
            ((2 : ℝ) / (k * (k + 1) : ℝ)) *
              Finset.sum (Finset.range (k + 1))
                (fun n ↦ (n : ℝ) * ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt)) := by
        simp_rw [projected_subgradient_strongly_convex_average_weight_eq_of_pos hk_pos]
        calc
          Finset.sum (Finset.range (k + 1))
              (fun n ↦
                (2 * (n : ℝ) / (k * (k + 1) : ℝ)) * ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt)) =
              Finset.sum (Finset.range (k + 1))
                (fun n ↦
                  ((2 : ℝ) / (k * (k + 1) : ℝ)) *
                    ((n : ℝ) * ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt))) := by
                      refine Finset.sum_congr rfl ?_
                      intro n hn
                      field_simp [hkR_pos.ne']
          _ =
              ((2 : ℝ) / (k * (k + 1) : ℝ)) *
                Finset.sum (Finset.range (k + 1))
                  (fun n ↦ (n : ℝ) * ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt)) := by
                    rw [← Finset.mul_sum]
      have hscaled :=
        mul_le_mul_of_nonneg_left hweighted (by positivity : 0 ≤ (2 : ℝ) / (k * (k + 1) : ℝ))
      rw [hrewrite]
      have hratio :
          ((2 : ℝ) / (k * (k + 1) : ℝ)) * (h_bound.L_f ^ (2 : ℕ) * k / σ) =
            2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ)) := by
        field_simp [hσ.ne', hkR_pos.ne']
      simpa [hratio] using hscaled
    have hconv :
        ConvexOn ℝ (effective_domain f) (fun z : E ↦ (f z).toReal) :=
      convexOn_toReal_of_is_convex_function h_problem.convex (fun z _ ↦ h_problem.ne_bot z)
    have hmem :
        ∀ n ∈ Finset.range (k + 1), (ambientIterate h_problem g t x0 n) ∈ effective_domain f := by
      intro n hn
      exact interior_subset (h_problem.feasible_subset_interior_effective_domain (iterate h_problem g t x0 n).property)
    have hJensen :
        (f (averageIterate h_problem g t x0 k)).toReal ≤
          Finset.sum (Finset.range (k + 1)) (fun n ↦ α[k](n) * (f (ambientIterate h_problem g t x0 n)).toReal) := by
      rw [averageIterate, projected_subgradient_strongly_convex_average_iterate_eq_sum]
      simpa [smul_eq_mul] using hconv.map_sum_le hnonneg hsum hmem
    have hsum_const :
        Finset.sum (Finset.range (k + 1)) (fun n ↦ α[k](n) * fOpt) = fOpt := by
      calc
        Finset.sum (Finset.range (k + 1)) (fun n ↦ α[k](n) * fOpt) =
            (Finset.sum (Finset.range (k + 1)) fun n ↦ α[k](n)) * fOpt := by
              exact (Finset.sum_mul (Finset.range (k + 1)) (fun n ↦ α[k](n)) fOpt).symm
        _ = fOpt := by
              rw [hsum]
              ring
    have hgap_rewrite :
        Finset.sum (Finset.range (k + 1)) (fun n ↦ α[k](n) * (f (ambientIterate h_problem g t x0 n)).toReal) - fOpt =
          Finset.sum (Finset.range (k + 1))
            (fun n ↦ α[k](n) * ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt)) := by
      calc
        Finset.sum (Finset.range (k + 1)) (fun n ↦ α[k](n) * (f (ambientIterate h_problem g t x0 n)).toReal) - fOpt =
            Finset.sum (Finset.range (k + 1)) (fun n ↦ α[k](n) * (f (ambientIterate h_problem g t x0 n)).toReal) -
              Finset.sum (Finset.range (k + 1)) (fun n ↦ α[k](n) * fOpt) := by
                rw [hsum_const]
        _ =
            Finset.sum (Finset.range (k + 1))
              (fun n ↦ α[k](n) * ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt)) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl ?_
                intro n hn
                ring
    -- Jensen converts the weighted value average into the value at the weighted iterate.
    calc
      (f (averageIterate h_problem g t x0 k)).toReal - fOpt ≤
          Finset.sum (Finset.range (k + 1)) (fun n ↦ α[k](n) * (f (ambientIterate h_problem g t x0 n)).toReal) - fOpt := by
            linarith
      _ =
          Finset.sum (Finset.range (k + 1))
            (fun n ↦ α[k](n) * ((f (ambientIterate h_problem g t x0 n)).toReal - fOpt)) := hgap_rewrite
      _ ≤ 2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ)) := hweighted_avg

-- Proof sketch: combine the averaged objective bound with the same quadratic growth estimate used for the best-iterate bound for
-- the strongly convex constrained objective `f + δ_C`. Rearranging the resulting inequality gives
-- the norm estimate for the averaged iterate.
/-- For a constrained objective with strong convexity modulus `σ > 0`, subgradients bounded by
`L_f` and projected subgradient steps of size `2 / (σ (n + 1))`, the strongly convex weighted
average at horizon `k` lies within `2 L_f / (σ √(k + 1))` of a constrained minimizer `xStar`. -/
theorem projected_subgradient_average_dist_le_of_strongly_convex_stepsize
    (h_strong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (hσ : 0 < σ)
    (h_subgrad :
      ∀ n, toDualMap ℝ E
          (g n (projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex g t x0 n)) ∈
        strongDualSubdifferential f (projected_subgradient_method_iterate C
          h_problem.feasible_nonempty h_problem.feasible_closed h_problem.feasible_convex g t x0 n))
    (h_stepsize : ∀ n, t n = 2 / (σ * (n + 1 : ℝ)))
    {xStar : E} (hxStar : xStar ∈ XStar) (k : ℕ) :
    ‖(projected_subgradient_strongly_convex_average_iterate h_problem g t x0 k) - xStar‖ ≤
      2 * h_bound.L_f / (σ * Real.sqrt (k + 1)) := by
  by_cases hk0 : k = 0
  · subst hk0
    -- The degenerate average is the initial iterate, so the value-gap estimate closes directly.
    rw [projected_subgradient_strongly_convex_average_iterate_zero]
    have hgap :
        (σ / 2) * ‖(ambientIterate h_problem g t x0 0) - xStar‖ ^ (2 : ℕ) ≤
          2 * h_bound.L_f ^ (2 : ℕ) / (σ * (0 + 1 : ℝ)) := by
      calc
        (σ / 2) * ‖(ambientIterate h_problem g t x0 0) - xStar‖ ^ (2 : ℕ) ≤ (f (ambientIterate h_problem g t x0 0)).toReal - fOpt := by
          exact
            IsConstrainedConvexProblem.quadratic_growth
              (h_problem := h_problem) h_strong hσ hxStar (iterate h_problem g t x0 0).property
        _ = (f (averageIterate h_problem g t x0 0)).toReal - fOpt := by
              rw [averageIterate, projected_subgradient_strongly_convex_average_iterate_zero]
        _ ≤ 2 * h_bound.L_f ^ (2 : ℕ) / (σ * (0 + 1 : ℝ)) := by
              simpa using
                projected_subgradient_average_value_gap_le_of_strongly_convex_stepsize
                  (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
                  h_strong hσ h_subgrad h_stepsize 0
    have hsq :
        ‖(ambientIterate h_problem g t x0 0) - xStar‖ ^ (2 : ℕ) ≤
          (2 * h_bound.L_f / (σ * Real.sqrt (0 + 1))) ^ (2 : ℕ) := by
      have hdist_sq :
          ‖(ambientIterate h_problem g t x0 0) - xStar‖ ^ (2 : ℕ) ≤
            4 * h_bound.L_f ^ (2 : ℕ) / (σ ^ (2 : ℕ) * (0 + 1 : ℝ)) := by
        have hsigma_half_pos : 0 < σ / 2 := by positivity
        have hgap' :
            ‖(ambientIterate h_problem g t x0 0) - xStar‖ ^ (2 : ℕ) * (σ / 2) ≤
              2 * h_bound.L_f ^ (2 : ℕ) / (σ * (0 + 1 : ℝ)) := by
          simpa [mul_comm] using hgap
        have hdiv :
            ‖(ambientIterate h_problem g t x0 0) - xStar‖ ^ (2 : ℕ) ≤
              (2 * h_bound.L_f ^ (2 : ℕ) / (σ * (0 + 1 : ℝ))) / (σ / 2) :=
          (le_div_iff₀ hsigma_half_pos).2 hgap'
        have hratio :
            (2 * h_bound.L_f ^ (2 : ℕ) / (σ * (0 + 1 : ℝ))) / (σ / 2) =
              4 * h_bound.L_f ^ (2 : ℕ) / (σ ^ (2 : ℕ) * (0 + 1 : ℝ)) := by
          field_simp [pow_two, hσ.ne']
          ring
        rw [hratio] at hdiv
        exact hdiv
      have hsqrt_sq : Real.sqrt ((0 : ℝ) + 1) ^ (2 : ℕ) = (0 : ℝ) + 1 := by
        exact Real.sq_sqrt (by positivity)
      have htarget_sq :
          (2 * h_bound.L_f / (σ * Real.sqrt (0 + 1))) ^ (2 : ℕ) =
            4 * h_bound.L_f ^ (2 : ℕ) / (σ ^ (2 : ℕ) * (0 + 1 : ℝ)) := by
        have hsqrt_ne : Real.sqrt ((0 : ℝ) + 1) ≠ 0 := by positivity
        field_simp [pow_two, hσ.ne', hsqrt_ne]
        nlinarith [hsqrt_sq]
      rw [htarget_sq]
      exact hdist_sq
    have hright_nonneg : 0 ≤ 2 * h_bound.L_f / (σ * Real.sqrt (0 + 1)) := by
      have hden_pos : 0 < σ * Real.sqrt ((0 : ℝ) + 1) := by
        positivity
      have hnum_nonneg : 0 ≤ 2 * h_bound.L_f := by
        nlinarith [h_bound.L_f_pos]
      exact div_nonneg hnum_nonneg hden_pos.le
    simpa using (sq_le_sq₀ (norm_nonneg _) hright_nonneg).mp hsq
  · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    rcases projected_subgradient_strongly_convex_average_weights_form_simplex
      (k := k) hk_pos with ⟨hnonneg, hsum⟩
    have hxavgC : (averageIterate h_problem g t x0 k) ∈ C := by
      rw [averageIterate, projected_subgradient_strongly_convex_average_iterate_eq_sum]
      exact
        Convex.sum_mem (s := C) (t := Finset.range (k + 1))
          (w := fun n ↦ α[k](n)) (z := fun n ↦ (ambientIterate h_problem g t x0 n)) h_problem.feasible_convex
          hnonneg hsum (fun n hn ↦ (iterate h_problem g t x0 n).property)
    have hgap :
        (σ / 2) * ‖(averageIterate h_problem g t x0 k) - xStar‖ ^ (2 : ℕ) ≤
          2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ)) := by
      calc
        (σ / 2) * ‖(averageIterate h_problem g t x0 k) - xStar‖ ^ (2 : ℕ) ≤ (f (averageIterate h_problem g t x0 k)).toReal - fOpt := by
          exact
            IsConstrainedConvexProblem.quadratic_growth
              (h_problem := h_problem) h_strong hσ hxStar hxavgC
        _ ≤ 2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ)) := by
          exact
            projected_subgradient_average_value_gap_le_of_strongly_convex_stepsize
              (h_problem := h_problem) (h_bound := h_bound) (g := g) (t := t) (x0 := x0)
              h_strong hσ h_subgrad h_stepsize k
    have hsq :
        ‖(averageIterate h_problem g t x0 k) - xStar‖ ^ (2 : ℕ) ≤
          (2 * h_bound.L_f / (σ * Real.sqrt (k + 1))) ^ (2 : ℕ) := by
      have hdist_sq :
          ‖(averageIterate h_problem g t x0 k) - xStar‖ ^ (2 : ℕ) ≤
            4 * h_bound.L_f ^ (2 : ℕ) / (σ ^ (2 : ℕ) * (k + 1 : ℝ)) := by
        have hsigma_half_pos : 0 < σ / 2 := by positivity
        have hgap' :
            ‖(averageIterate h_problem g t x0 k) - xStar‖ ^ (2 : ℕ) * (σ / 2) ≤
              2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ)) := by
          simpa [mul_comm] using hgap
        have hdiv :
            ‖(averageIterate h_problem g t x0 k) - xStar‖ ^ (2 : ℕ) ≤
              (2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ))) / (σ / 2) :=
          (le_div_iff₀ hsigma_half_pos).2 hgap'
        have hratio :
            (2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ))) / (σ / 2) =
              4 * h_bound.L_f ^ (2 : ℕ) / (σ ^ (2 : ℕ) * (k + 1 : ℝ)) := by
          field_simp [pow_two, hσ.ne']
          ring
        rw [hratio] at hdiv
        exact hdiv
      have hsqrt_sq : Real.sqrt ((k : ℝ) + 1) ^ (2 : ℕ) = (k : ℝ) + 1 := by
        exact Real.sq_sqrt (by positivity)
      have htarget_sq :
          (2 * h_bound.L_f / (σ * Real.sqrt (k + 1))) ^ (2 : ℕ) =
            4 * h_bound.L_f ^ (2 : ℕ) / (σ ^ (2 : ℕ) * (k + 1 : ℝ)) := by
        have hsqrt_ne : Real.sqrt ((k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [pow_two, hσ.ne', hsqrt_ne]
        nlinarith [hsqrt_sq]
      rw [htarget_sq]
      exact hdist_sq
    have hright_nonneg : 0 ≤ 2 * h_bound.L_f / (σ * Real.sqrt (k + 1)) := by
      have hden_pos : 0 < σ * Real.sqrt ((k : ℝ) + 1) := by
        positivity
      have hnum_nonneg : 0 ≤ 2 * h_bound.L_f := by
        nlinarith [h_bound.L_f_pos]
      exact div_nonneg hnum_nonneg hden_pos.le
    -- The squared bound matches the square of the claimed radius exactly.
    exact (sq_le_sq₀ (norm_nonneg _) hright_nonneg).mp hsq

/-- For a positive modulus `σ` and tolerance `ε`, the iteration threshold
`2 L_f² / (σ ε) - 1 ≤ k` implies the rate bound `2 L_f² / (σ (k + 1)) ≤ ε`. -/
theorem strongly_convex_stepsize_rate_bound_le_epsilon_of_iteration_count
    (Lf σ ε : ℝ) (k : ℕ) (hσ : 0 < σ) (hε : 0 < ε)
    (hk : 2 * Lf ^ (2 : ℕ) / (σ * ε) - 1 ≤ (k : ℝ)) :
    2 * Lf ^ (2 : ℕ) / (σ * (k + 1 : ℝ)) ≤ ε := by
  have hk' : 2 * Lf ^ (2 : ℕ) / (σ * ε) ≤ (k : ℝ) + 1 := by
    nlinarith
  have hσε : 0 < σ * ε := mul_pos hσ hε
  have hnum : 2 * Lf ^ (2 : ℕ) ≤ ((k : ℝ) + 1) * (σ * ε) := by
    rw [div_le_iff₀ hσε] at hk'
    exact hk'
  have hdenom : 0 < σ * (k + 1 : ℝ) := by positivity
  rw [div_le_iff₀ hdenom]
  nlinarith [hnum]

/-- For a constrained objective with strong convexity modulus `σ > 0` and subgradients
bounded by `L_f`, projected subgradient steps of size `2 / (σ (n + 1))` give a best
objective gap of at most `ε > 0` over the first `k + 1` iterates whenever
`2 L_f² / (σ ε) - 1 ≤ k`. -/
theorem projected_subgradient_best_gap_le_of_strongly_convex_iteration_count
    (h_strong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (hσ : 0 < σ) (ε : ℝ) (k : ℕ) (hε : 0 < ε)
    (h_subgrad :
      ∀ n, toDualMap ℝ E
          (g n (projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex g t x0 n)) ∈
        strongDualSubdifferential f (projected_subgradient_method_iterate C
          h_problem.feasible_nonempty h_problem.feasible_closed h_problem.feasible_convex g t x0 n))
    (h_stepsize : ∀ n, t n = 2 / (σ * (n + 1 : ℝ)))
    (hk : 2 * h_bound.L_f ^ (2 : ℕ) / (σ * ε) - 1 ≤ (k : ℝ)) :
    best_achieved_function_value (fun x ↦ (f x).toReal)
      (projected_subgradient_method_iterate C h_problem.feasible_nonempty
        h_problem.feasible_closed h_problem.feasible_convex g t x0) k - fOpt ≤ ε := by
  rcases h_problem.optimal_set_nonempty with ⟨xStar, hxStar⟩
  have h_rate :
      best_achieved_function_value (fun x ↦ (f x).toReal)
        (ambientIterate h_problem g t x0) k - fOpt ≤
        2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ)) :=
    projected_subgradient_best_value_gap_le_of_strongly_convex_stepsize
      h_problem h_bound g t x0 h_strong hσ h_subgrad h_stepsize hxStar k
  have h_eps_rate :
      2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ)) ≤ ε :=
    strongly_convex_stepsize_rate_bound_le_epsilon_of_iteration_count
      h_bound.L_f σ ε k hσ hε hk
  exact h_rate.trans h_eps_rate

/-- For a constrained objective with strong convexity modulus `σ > 0` and subgradients
bounded by `L_f`, projected subgradient steps of size `2 / (σ (n + 1))` give an objective
gap of at most `ε > 0` at the strongly convex weighted average iterate whenever
`2 L_f² / (σ ε) - 1 ≤ k`. -/
theorem projected_subgradient_average_gap_le_of_strongly_convex_iteration_count
    (h_strong : StrongConvexOn (effective_domain f) σ (fun x ↦ (f x).toReal))
    (hσ : 0 < σ) (ε : ℝ) (k : ℕ) (hε : 0 < ε)
    (h_subgrad :
      ∀ n, toDualMap ℝ E
          (g n (projected_subgradient_method C h_problem.feasible_nonempty
            h_problem.feasible_closed h_problem.feasible_convex g t x0 n)) ∈
        strongDualSubdifferential f (projected_subgradient_method_iterate C
          h_problem.feasible_nonempty h_problem.feasible_closed h_problem.feasible_convex g t x0 n))
    (h_stepsize : ∀ n, t n = 2 / (σ * (n + 1 : ℝ)))
    (hk : 2 * h_bound.L_f ^ (2 : ℕ) / (σ * ε) - 1 ≤ (k : ℝ)) :
    (f (projected_subgradient_strongly_convex_average_iterate h_problem g t x0 k)).toReal - fOpt ≤
      ε := by
  have h_rate :
      (f (projected_subgradient_strongly_convex_average_iterate h_problem g t x0 k)).toReal - fOpt ≤
        2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ)) :=
    projected_subgradient_average_value_gap_le_of_strongly_convex_stepsize
      h_problem h_bound g t x0 h_strong hσ h_subgrad h_stepsize k
  have h_eps_rate :
      2 * h_bound.L_f ^ (2 : ℕ) / (σ * (k + 1 : ℝ)) ≤ ε :=
    strongly_convex_stepsize_rate_bound_le_epsilon_of_iteration_count
      h_bound.L_f σ ε k hσ hε hk
  exact h_rate.trans h_eps_rate

end
