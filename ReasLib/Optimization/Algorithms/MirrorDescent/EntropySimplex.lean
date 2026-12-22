/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shu Miao, Zhiyan Wang, Suwan Wu, Changyu Zou, Xinyi Guo, Yunxi Duan, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Optimization.EntropyBregman
public import ReasLib.Analysis.Convex.StandardSimplex
public import ReasLib.Data.Real.Positive
public import ReasLib.Optimization.Algorithms.MirrorDescent.RealIteration
public import ReasLib.Optimization.Algorithms.MirrorDescent.Stepsize
public import ReasLib.Optimization.BestValue
public import ReasLib.Optimization.Problems.ConstrainedProblem

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import ReasLib.Analysis.Convex.Softmax
import ReasLib.Analysis.Normed.Lp.Dual
import ReasLib.Optimization.Algorithms.Subgradient.FundamentalInequality

/-!
# Entropy mirror descent on the simplex

Negative entropy gives a multiplicative update on the standard simplex. Each
positive coordinate is multiplied by an exponential of its scaled negative
subgradient component, then the coordinates are normalized to sum to one.
Starting at the uniform point preserves positivity and bounds the initial
Bregman distance by the logarithm of the dimension.

The one-step Bregman decrease yields a fixed-horizon bound on the best
objective gap using the sup norm of subgradients. The module compares this
bound with the Euclidean bound and estimates their ratio.

## References

* Amir Beck, *First-Order Methods in Optimization* (2017), Chapter 9.
-/

public section

noncomputable section

open WithLp (toLp)
open scoped BigOperators Gradient

/-- The Euclidean upper bound on the unit simplex used for comparison with the entropy-based
mirror-descent bound, indexed by the positive Euclidean Lipschitz constant `L_{f,2}`. -/
@[expose] def simplex_euclidean_upper_bound (Lf2 : PosReal) (N : ℕ) : ℝ :=
  Real.sqrt 2 * Lf2 / Real.sqrt (N + 1 : ℝ)

/-- The non-Euclidean mirror-descent upper bound on the unit simplex with the `ℓ_1` norm,
negative entropy mirror map, and uniform initialization `x⁰ = (1 / n)e`, indexed by the positive
sup-norm Lipschitz constant `L_{f,∞}`. -/
@[expose] def simplex_non_euclidean_upper_bound (n : ℕ) (LfInf : PosReal) (N : ℕ) : ℝ :=
  Real.sqrt (2 * Real.log (n : ℝ)) * LfInf / Real.sqrt (N + 1 : ℝ)

/-- The comparison ratio of the simplex non-Euclidean and Euclidean upper bounds for a positive
sup-norm constant `L_{f,∞}` and a positive Euclidean constant `L_{f,2}`. The positivity is part
of the input type, so the quotient is a genuine ratio rather than a totalized
division-by-zero expression. -/
@[expose] def simplex_efficiency_ratio (n : ℕ) (LfInf Lf2 : PosReal) : ℝ :=
  Real.sqrt (Real.log (n : ℝ)) * LfInf / Lf2

section

variable {n : ℕ}

/-- At a positive base point, a feasible minimizer of the entropy mirror-descent objective
has coordinates given by softmax of the log coordinates shifted by the scaled subgradient. -/
private lemma entropySimplexStep_eq_softmax
    (x g xNext : EuclideanSpace ℝ (Fin n)) (t : ℝ) (hx_pos : ∀ i, 0 < x i)
    (hxNext : xNext ∈ toLp 2 '' standardSimplex ℝ (Fin n))
    (hmin : IsMinOn
      (ReasLib.Optimization.Algorithms.MirrorDescent.mirror_descent_update_objective
        (fun z : EuclideanSpace ℝ (Fin n) ↦ (negative_entropy_function n z).toReal) x g t)
      (toLp 2 '' standardSimplex ℝ (Fin n) : Set (EuclideanSpace ℝ (Fin n))) xNext) :
    xNext.ofLp = softmax_point (fun i ↦ Real.log (x i) - t * g i) := by
  let yShift : Fin n → ℝ := fun i ↦ Real.log (x i) + 1 - t * g i
  let yBase : Fin n → ℝ := fun i ↦ Real.log (x i) - t * g i
  have hgrad :
      ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ (negative_entropy_function n z).toReal) x =
        toLp 2 (fun i ↦ Real.log (x i) + 1) := by
    ext i
    simpa using ReasLib.gradient_negativeEntropyToReal_apply x hx_pos i
  have hlinear : t • g - toLp 2 (fun i ↦ Real.log (x i) + 1) =
      toLp 2 (fun i ↦ -yShift i) := by
    ext i
    simp [yShift]
  have hobj (z : EuclideanSpace ℝ (Fin n)) (hz : z.ofLp ∈ standardSimplex ℝ (Fin n)) :
      ReasLib.Optimization.Algorithms.MirrorDescent.mirror_descent_update_objective
          (fun z : EuclideanSpace ℝ (Fin n) ↦ (negative_entropy_function n z).toReal) x g t z =
        entropy_linear_objective yShift z.ofLp := by
    rw [ReasLib.Optimization.Algorithms.MirrorDescent.mirror_descent_update_objective_apply,
      hgrad, hlinear, ReasLib.negativeEntropyToReal_eq_sum_mul_log_of_nonneg z hz.1]
    rw [show inner ℝ (toLp 2 (fun i ↦ -yShift i)) z = ∑ i, -yShift i * z i by
      simpa [dotProduct, mul_comm] using
        EuclideanSpace.inner_toLp_toLp (fun i ↦ -yShift i) z.ofLp]
    rw [entropy_linear_objective]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  have hxNext_simplex := memDelta_iff_ofLp_mem_stdSimplex.mp hxNext
  have hmin_linear : IsMinOn (entropy_linear_objective yShift) (standardSimplex ℝ (Fin n))
      xNext.ofLp := by
    rw [isMinOn_iff]
    intro z hz
    have hz_image : toLp 2 z ∈ toLp 2 '' standardSimplex ℝ (Fin n) := ⟨z, hz, rfl⟩
    have hle := (isMinOn_iff.mp hmin) (toLp 2 z) hz_image
    rw [hobj xNext hxNext_simplex, hobj (toLp 2 z) (by simpa using hz)] at hle
    simpa using hle
  calc
    xNext.ofLp = softmax_point yShift :=
      softmax_eq_of_min yShift xNext.ofLp hxNext_simplex hmin_linear
    _ = softmax_point yBase := by
      simpa [yShift, yBase, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (softmax_point_add_const yBase 1)

/-- The sum of stepsizes through any finite horizon of an entropy mirror-descent trajectory
on the simplex is strictly positive. -/
lemma simplexPositiveStepsizePrefixSum_pos
    {f : EuclideanSpace ℝ (Fin n) → EReal} {x g : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (h_traj :
      ReasLib.Optimization.Algorithms.MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal)
        (fun y ↦ (negative_entropy_function n y).toReal)
        (toLp 2 '' standardSimplex ℝ (Fin n) : Set (EuclideanSpace ℝ (Fin n)))
        x
        g
        t)
    (N : ℕ) :
    0 < Finset.sum (Finset.range (N + 1)) (fun k ↦ t k) := by
  -- The initial positive stepsize already appears in every finite prefix.
  have hmem : 0 ∈ Finset.range (N + 1) := by
    simp
  have hle :
      t 0 ≤ Finset.sum (Finset.range (N + 1)) (fun k ↦ t k) := by
    simpa using
      (Finset.single_le_sum (fun k _ ↦ le_of_lt (h_traj.stepsize_pos k)) hmem)
  exact lt_of_lt_of_le (h_traj.stepsize_pos 0) hle

/-- Every iterate of an entropy mirror-descent trajectory on the simplex has strictly
positive coordinates when initialized at the uniform point. -/
lemma simplexMirrorDescentIterate_pos
    (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → EReal}
    {x g : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (h_traj :
      ReasLib.Optimization.Algorithms.MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal)
        (fun y ↦ (negative_entropy_function n y).toReal)
        (toLp 2 '' standardSimplex ℝ (Fin n) : Set (EuclideanSpace ℝ (Fin n)))
        x
        g
        t)
    (hx0 : x 0 = (uniform_simplex_point hn : EuclideanSpace ℝ (Fin n))) :
    ∀ k i, 0 < (x k).ofLp i := by
  intro k
  induction k with
  | zero =>
      intro i
      -- The uniform initialization has every coordinate equal to `1 / n`.
      rw [hx0, coe_uniform_simplex_point hn]
      have hn_real : 0 < (n : ℝ) := by
        exact_mod_cast hn
      positivity
  | succ k ih =>
      intro i
      have hsoftmax :=
        entropySimplexStep_eq_softmax (x k) (g k) (x (k + 1)) (t k) ih
          (h_traj.mem_feasible_set (k + 1)) (h_traj.isMinOn k)
      simpa [hsoftmax] using
        softmax_point_pos (fun j ↦ Real.log ((x k).ofLp j) - t k * g k j) i

/-- For an entropy mirror-descent trajectory initialized at the uniform point, the forward
step pairing against any feasible comparator is bounded by the three-term Bregman drop. -/
lemma simplexMirrorDescentObjectiveComparison
    (hn : 0 < n)
    {f : EuclideanSpace ℝ (Fin n) → EReal}
    {x g : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (h_traj :
      ReasLib.Optimization.Algorithms.MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal)
        (fun y ↦ (negative_entropy_function n y).toReal)
        (toLp 2 '' standardSimplex ℝ (Fin n) : Set (EuclideanSpace ℝ (Fin n)))
        x
        g
        t)
    (hx0 : x 0 = (uniform_simplex_point hn : EuclideanSpace ℝ (Fin n)))
    (k : ℕ) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ toLp 2 '' standardSimplex ℝ (Fin n)) :
    t k * inner ℝ (g k) (x (k + 1) - u) ≤
      B[negative_entropy_function n] u (x k) - B[negative_entropy_function n] u (x (k + 1)) - B[negative_entropy_function n] (x (k + 1)) (x k) := by
  have hxkNext_simplex : (x (k + 1)).ofLp ∈ standardSimplex ℝ (Fin n) :=
    (memDelta_iff_ofLp_mem_stdSimplex (n := n)).mp (h_traj.mem_feasible_set (k + 1))
  have hu_simplex : u.ofLp ∈ standardSimplex ℝ (Fin n) :=
    (memDelta_iff_ofLp_mem_stdSimplex (n := n)).mp hu
  have hxk_pos := simplexMirrorDescentIterate_pos (n := n) hn h_traj hx0 k
  have hxkNext_pos := simplexMirrorDescentIterate_pos (n := n) hn h_traj hx0 (k + 1)
  have hsoftmax :=
    entropySimplexStep_eq_softmax (x k) (g k) (x (k + 1)) (t k) hxk_pos
      (h_traj.mem_feasible_set (k + 1)) (h_traj.isMinOn k)
  have huxk :=
    ReasLib.negativeEntropyBregman_eq_kl_of_memSimplex hu (h_traj.mem_feasible_set k) hxk_pos
  have huxkNext :=
    ReasLib.negativeEntropyBregman_eq_kl_of_memSimplex hu (h_traj.mem_feasible_set (k + 1))
      hxkNext_pos
  have hxkNextxk :=
    ReasLib.negativeEntropyBregman_eq_kl_of_memSimplex
      (h_traj.mem_feasible_set (k + 1)) (h_traj.mem_feasible_set k) hxk_pos
  let y : Fin n → ℝ := fun i ↦ Real.log ((x k).ofLp i) - t k * g k i
  let c : ℝ := Real.log (∑ j, Real.exp (y j))
  have hlogRatio :
      ∀ i : Fin n,
        Real.log (((x (k + 1)).ofLp i) / ((x k).ofLp i)) = -t k * g k i - c := by
    intro i
    rw [hsoftmax]
    rw [Real.log_div (softmax_point_pos y i).ne' (hxk_pos i).ne']
    rw [softmax_point_log (y := y) i]
    simp [y, c]
    ring
  have hterm :
      ∀ i : Fin n,
        u.ofLp i * Real.log (u.ofLp i / (x k).ofLp i) -
            u.ofLp i * Real.log (u.ofLp i / (x (k + 1)).ofLp i) -
            (x (k + 1)).ofLp i * Real.log ((x (k + 1)).ofLp i / (x k).ofLp i) =
          (u.ofLp i - (x (k + 1)).ofLp i) *
            Real.log (((x (k + 1)).ofLp i) / ((x k).ofLp i)) := by
    intro i
    by_cases hui : u.ofLp i = 0
    · simp [hui]
    · rw [Real.log_div hui (hxk_pos i).ne', Real.log_div hui (hxkNext_pos i).ne']
      rw [Real.log_div (hxkNext_pos i).ne' (hxk_pos i).ne']
      ring
  have hsum_zero : ∑ i, ((x (k + 1)).ofLp i - u.ofLp i) = 0 := by
    rw [Finset.sum_sub_distrib, hxkNext_simplex.2, hu_simplex.2]
    ring
  have hinner :
      inner ℝ (g k) (x (k + 1) - u) =
        ∑ i, g k i * ((x (k + 1)).ofLp i - u.ofLp i) := by
    calc
      inner ℝ (g k) (x (k + 1) - u) =
          dotProduct (g k).ofLp (x (k + 1) - u).ofLp := by
            simpa [dotProduct_comm] using
              (EuclideanSpace.inner_toLp_toLp (g k).ofLp (x (k + 1) - u).ofLp)
      _ = ∑ i, g k i * ((x (k + 1)).ofLp i - u.ofLp i) := by
            simp [dotProduct]
  have hthreePoint :
      B[negative_entropy_function n] u (x k) - B[negative_entropy_function n] u (x (k + 1)) - B[negative_entropy_function n] (x (k + 1)) (x k) =
        t k * inner ℝ (g k) (x (k + 1) - u) := by
    calc
      B[negative_entropy_function n] u (x k) - B[negative_entropy_function n] u (x (k + 1)) - B[negative_entropy_function n] (x (k + 1)) (x k)
          = ∑ i,
              (u.ofLp i * Real.log (u.ofLp i / (x k).ofLp i) -
                u.ofLp i * Real.log (u.ofLp i / (x (k + 1)).ofLp i) -
                (x (k + 1)).ofLp i * Real.log ((x (k + 1)).ofLp i / (x k).ofLp i)) := by
              rw [huxk, huxkNext, hxkNextxk, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      _ = ∑ i,
            (u.ofLp i - (x (k + 1)).ofLp i) *
              Real.log (((x (k + 1)).ofLp i) / ((x k).ofLp i)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            exact hterm i
      _ = ∑ i, (u.ofLp i - (x (k + 1)).ofLp i) * (-t k * g k i - c) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [hlogRatio i]
      _ = ∑ i,
            ((t k * g k i) * ((x (k + 1)).ofLp i - u.ofLp i) +
              c * ((x (k + 1)).ofLp i - u.ofLp i)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
      _ =
          ∑ i, (t k * g k i) * ((x (k + 1)).ofLp i - u.ofLp i) +
            ∑ i, c * ((x (k + 1)).ofLp i - u.ofLp i) := by
              rw [Finset.sum_add_distrib]
      _ =
          ∑ i, (t k * g k i) * ((x (k + 1)).ofLp i - u.ofLp i) +
            c * ∑ i, ((x (k + 1)).ofLp i - u.ofLp i) := by
              rw [Finset.mul_sum]
      _ = ∑ i, (t k * g k i) * ((x (k + 1)).ofLp i - u.ofLp i) := by
            rw [hsum_zero]
            ring
      _ = t k * ∑ i, g k i * ((x (k + 1)).ofLp i - u.ofLp i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl ?_
            intro i hi
            ring
      _ = t k * inner ℝ (g k) (x (k + 1) - u) := by
            rw [hinner]
  linarith [hthreePoint]

/-- For an entropy mirror-descent trajectory from the uniform point, the step displacement
pairing is bounded by its Bregman correction plus half the squared stepsize times the realized
squared ℓ∞ subgradient norm. -/
lemma simplexNegativeEntropyStepDisplacement_le_bregmanCorrection
    (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → EReal}
    {x g : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (h_traj :
      ReasLib.Optimization.Algorithms.MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal)
        (fun y ↦ (negative_entropy_function n y).toReal)
        (toLp 2 '' standardSimplex ℝ (Fin n) : Set (EuclideanSpace ℝ (Fin n)))
        x
        g
        t)
    (hx0 : x 0 = (uniform_simplex_point hn : EuclideanSpace ℝ (Fin n)))
    (k : ℕ) :
    t k * inner ℝ (g k) (x k - x (k + 1)) ≤
      B[negative_entropy_function n] (x (k + 1)) (x k) +
        ((t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) / 2 := by
  have hxk_simplex : x k ∈ toLp 2 '' standardSimplex ℝ (Fin n) := h_traj.mem_feasible_set k
  have hxkNext_simplex : x (k + 1) ∈ toLp 2 '' standardSimplex ℝ (Fin n) := h_traj.mem_feasible_set (k + 1)
  have hxk_pos := simplexMirrorDescentIterate_pos (n := n) hn h_traj hx0 k
  let a : ℝ := ‖toLp 1 (fun i ↦ x k i - x (k + 1) i)‖
  let b : ℝ := ‖toLp ⊤ (fun i ↦ g k i)‖
  have hl1_symm :
      ‖toLp 1 (fun i ↦ x (k + 1) i - x k i)‖ =
        ‖toLp 1 (fun i ↦ x k i - x (k + 1) i)‖ := by
    have hfun :
        (fun i ↦ x (k + 1) i - x k i) =
          fun i ↦ -(x k i - x (k + 1) i) := by
      funext i
      ring
    have hneg :
        toLp 1 (fun i ↦ x (k + 1) i - x k i) =
          -toLp 1 (fun i ↦ x k i - x (k + 1) i) := by
      ext i
      simp
    rw [hneg]
    simp
  have hbreg :
      (1 / 2 : ℝ) * a ^ (2 : ℕ) ≤ B[negative_entropy_function n] (x (k + 1)) (x k) := by
    -- Use the entropy Bregman lower bound at the current positive iterate `x k`.
    simpa [a, hl1_symm] using
      negativeEntropyBregman_ge_halfL1Sq_of_memSimplex
        (n := n) hxkNext_simplex hxk_simplex hxk_pos
  have hpair :
      inner ℝ (g k) (x k - x (k + 1)) ≤ b * a := by
    -- Bound the mixed term by the `ℓ_∞/ℓ₁` dual pairing estimate.
    let d := x k - x (k + 1)
    have hinner : inner ℝ (g k) d = ∑ i, g k i * d i := by
      simpa [dotProduct, mul_comm] using EuclideanSpace.inner_toLp_toLp (g k).ofLp d.ofLp
    have hl1 : a = ∑ i, |d i| := by
      dsimp [a]
      rw [PiLp.norm_eq_sum (p := (1 : ENNReal)) (by norm_num)]
      simp [d]
    rw [hinner, hl1]
    simpa only [b, PiLp.norm_toLp] using
      CoordinatePairing.dot_le_norm_mul_sum_abs (g k).ofLp d.ofLp
  have hyoung :
      t k * (b * a) ≤ (1 / 2 : ℝ) * a ^ (2 : ℕ) + ((t k) ^ (2 : ℕ) * b ^ (2 : ℕ)) / 2 := by
    have hsq_nonneg : 0 ≤ (a - t k * b) ^ (2 : ℕ) := sq_nonneg (a - t k * b)
    nlinarith
  -- Combine the dual-pairing bound with Young's inequality and the Bregman lower bound.
  calc
    t k * inner ℝ (g k) (x k - x (k + 1)) ≤ t k * (b * a) := by
      have ht_nonneg : 0 ≤ t k := le_of_lt (h_traj.stepsize_pos k)
      exact mul_le_mul_of_nonneg_left hpair ht_nonneg
    _ ≤ (1 / 2 : ℝ) * a ^ (2 : ℕ) + ((t k) ^ (2 : ℕ) * b ^ (2 : ℕ)) / 2 := hyoung
    _ ≤ B[negative_entropy_function n] (x (k + 1)) (x k) + ((t k) ^ (2 : ℕ) * b ^ (2 : ℕ)) / 2 := by
      linarith
    _ = B[negative_entropy_function n] (x (k + 1)) (x k) +
          ((t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) / 2 := by
        simp [b]

/-- For a uniformly initialized entropy mirror-descent trajectory and an optimal point,
the running-best gap through iteration `N` is bounded by the initial Bregman distance plus
the realized squared ℓ∞ correction, divided by the sum of stepsizes. -/
lemma simplexNegativeEntropyBestGapLeWithNormCorrection
    (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → EReal} {XStar : Set (EuclideanSpace ℝ (Fin n))} {fOpt : ℝ}
    (h_problem : IsConstrainedConvexProblem f (toLp 2 '' standardSimplex ℝ (Fin n) : Set (EuclideanSpace ℝ (Fin n))) XStar fOpt)
    {x g : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (h_traj :
      ReasLib.Optimization.Algorithms.MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal)
        (fun y ↦ (negative_entropy_function n y).toReal)
        (toLp 2 '' standardSimplex ℝ (Fin n) : Set (EuclideanSpace ℝ (Fin n)))
        x
        g
        t)
    (hx0 : x 0 = (uniform_simplex_point hn : EuclideanSpace ℝ (Fin n)))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ XStar)
    (N : ℕ) :
    best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt ≤
      (B[negative_entropy_function n] xStar (x 0) +
          (1 / 2) *
            Finset.sum (Finset.range (N + 1))
              (fun k ↦ (t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ))) /
        Finset.sum (Finset.range (N + 1)) (fun k ↦ t k) := by
  have hxStar_data :
      xStar ∈ toLp 2 '' standardSimplex ℝ (Fin n) ∧
        IsMinOn f (toLp 2 '' standardSimplex ℝ (Fin n) : Set (EuclideanSpace ℝ (Fin n))) xStar := by
    simpa [h_problem.optimal_set_eq] using hxStar
  have hxStar_value :
      (f xStar).toReal = fOpt :=
    optimal_point_toReal_eq_fOpt h_problem hxStar
  have hpointwise :
      ∀ k ∈ Finset.range (N + 1),
        t k * ((f (x k)).toReal - fOpt) ≤
          B[negative_entropy_function n] xStar (x k) - B[negative_entropy_function n] xStar (x (k + 1)) +
            ((t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) / 2 := by
    intro k hk
    have hgap :
        (f (x k)).toReal - fOpt ≤ inner ℝ (g k) (x k - xStar) := by
      have hsub := h_traj.subgradient_mem k
      rw [mem_euclideanSubdifferentialAt_iff, subdifferentialAt, mem_strongDualSubdifferential,
        mem_subdifferential, is_subgradient_at_coe_iff] at hsub
      -- The selected Euclidean subgradient bounds the current optimality gap by the pairing
      -- toward the chosen optimal point `xStar`.
      have hpointwise_gap :
          (f xStar).toReal ≥ (f (x k)).toReal + inner ℝ (g k) (xStar - x k) := hsub xStar
      have hreverse :
          inner ℝ (g k) (xStar - x k) = -inner ℝ (g k) (x k - xStar) := by
        rw [show xStar - x k = -(x k - xStar) by abel, inner_neg_right]
      rw [hxStar_value] at hpointwise_gap
      nlinarith [hpointwise_gap, hreverse]
    have hforward :
        t k * inner ℝ (g k) (x (k + 1) - xStar) ≤
          B[negative_entropy_function n] xStar (x k) - B[negative_entropy_function n] xStar (x (k + 1)) - B[negative_entropy_function n] (x (k + 1)) (x k) := by
      -- The simplex mirror-descent minimizer inequality gives the forward Bregman drop.
      simpa using simplexMirrorDescentObjectiveComparison
        (n := n) (hn := hn) (h_traj := h_traj) (hx0 := hx0) k hxStar_data.1
    have hdisplacement :
        t k * inner ℝ (g k) (x k - x (k + 1)) ≤
          B[negative_entropy_function n] (x (k + 1)) (x k) +
            ((t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) / 2 :=
      simplexNegativeEntropyStepDisplacement_le_bregmanCorrection
        (n := n) hn h_traj hx0 k
    have hgap_mul :
        t k * ((f (x k)).toReal - fOpt) ≤
          t k * inner ℝ (g k) (x k - xStar) := by
      exact mul_le_mul_of_nonneg_left hgap (le_of_lt (h_traj.stepsize_pos k))
    have hsplit :
        t k * inner ℝ (g k) (x k - xStar) =
          t k * inner ℝ (g k) (x (k + 1) - xStar) +
            t k * inner ℝ (g k) (x k - x (k + 1)) := by
      -- Split the step pairing into the forward comparison term and the step displacement term.
      have hdecomp : x k - xStar = (x (k + 1) - xStar) + (x k - x (k + 1)) := by
        abel
      rw [hdecomp, inner_add_right]
      ring
    -- Combine the optimality-gap pairing bound with the forward Bregman drop and the correction.
    calc
      t k * ((f (x k)).toReal - fOpt) ≤ t k * inner ℝ (g k) (x k - xStar) := hgap_mul
      _ =
          t k * inner ℝ (g k) (x (k + 1) - xStar) +
            t k * inner ℝ (g k) (x k - x (k + 1)) := hsplit
      _ ≤
          (B[negative_entropy_function n] xStar (x k) - B[negative_entropy_function n] xStar (x (k + 1)) - B[negative_entropy_function n] (x (k + 1)) (x k)) +
            (B[negative_entropy_function n] (x (k + 1)) (x k) +
              ((t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) / 2) := by
                exact add_le_add hforward hdisplacement
      _ =
          B[negative_entropy_function n] xStar (x k) - B[negative_entropy_function n] xStar (x (k + 1)) +
            ((t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) / 2 := by
              ring
  have hweighted :
      Finset.sum (Finset.range (N + 1)) (fun k ↦ t k * ((f (x k)).toReal - fOpt)) ≤
        B[negative_entropy_function n] xStar (x 0) +
          (1 / 2 : ℝ) *
            Finset.sum (Finset.range (N + 1))
              (fun k ↦ (t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) := by
    have hsum_le := Finset.sum_le_sum hpointwise
    have hsplit :
        Finset.sum (Finset.range (N + 1))
            (fun k ↦
              (B[negative_entropy_function n] xStar (x k) - B[negative_entropy_function n] xStar (x (k + 1))) +
                ((t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) / 2) =
          Finset.sum (Finset.range (N + 1))
              (fun k ↦ B[negative_entropy_function n] xStar (x k) - B[negative_entropy_function n] xStar (x (k + 1))) +
            Finset.sum (Finset.range (N + 1))
              (fun k ↦ ((t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) / 2) := by
      -- Separate the exact Bregman telescope from the realized norm-correction prefix.
      rw [Finset.sum_add_distrib]
    have htele :
        Finset.sum (Finset.range (N + 1))
            (fun k ↦ B[negative_entropy_function n] xStar (x k) - B[negative_entropy_function n] xStar (x (k + 1))) =
          B[negative_entropy_function n] xStar (x 0) - B[negative_entropy_function n] xStar (x (N + 1)) := by
      -- The Bregman-drop prefix is an exact finite telescope.
      exact Finset.sum_range_sub' (fun k ↦ B[negative_entropy_function n] xStar (x k)) (N + 1)
    have htail_nonneg :
        0 ≤ B[negative_entropy_function n] xStar (x (N + 1)) := by
      have hxN_simplex : x (N + 1) ∈ toLp 2 '' standardSimplex ℝ (Fin n) := h_traj.mem_feasible_set (N + 1)
      have hxN_pos := simplexMirrorDescentIterate_pos (n := n) hn h_traj hx0 (N + 1)
      have hhalf_le :
          (1 / 2 : ℝ) * ‖toLp 1 (fun i ↦ xStar i - x (N + 1) i)‖ ^ (2 : ℕ) ≤
            B[negative_entropy_function n] xStar (x (N + 1)) := by
        simpa using
          negativeEntropyBregman_ge_halfL1Sq_of_memSimplex
            (n := n) hxStar_data.1 hxN_simplex hxN_pos
      have hhalf_nonneg :
          0 ≤ (1 / 2 : ℝ) * ‖toLp 1 (fun i ↦ xStar i - x (N + 1) i)‖ ^ (2 : ℕ) := by
        have hnorm_nonneg : 0 ≤ ‖toLp 1 (fun i ↦ xStar i - x (N + 1) i)‖ := norm_nonneg _
        nlinarith
      linarith
    calc
      Finset.sum (Finset.range (N + 1)) (fun k ↦ t k * ((f (x k)).toReal - fOpt))
        ≤ Finset.sum (Finset.range (N + 1))
            (fun k ↦
              (B[negative_entropy_function n] xStar (x k) - B[negative_entropy_function n] xStar (x (k + 1))) +
                ((t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) / 2) := hsum_le
      _ =
          Finset.sum (Finset.range (N + 1))
              (fun k ↦ B[negative_entropy_function n] xStar (x k) - B[negative_entropy_function n] xStar (x (k + 1))) +
            Finset.sum (Finset.range (N + 1))
              (fun k ↦ ((t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) / 2) := hsplit
      _ =
          (B[negative_entropy_function n] xStar (x 0) - B[negative_entropy_function n] xStar (x (N + 1))) +
            Finset.sum (Finset.range (N + 1))
              (fun k ↦ ((t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) / 2) := by
            rw [htele]
      _ ≤
          B[negative_entropy_function n] xStar (x 0) +
            Finset.sum (Finset.range (N + 1))
              (fun k ↦ ((t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) / 2) := by
            linarith
      _ =
          B[negative_entropy_function n] xStar (x 0) +
            (1 / 2 : ℝ) *
              Finset.sum (Finset.range (N + 1))
                (fun k ↦ (t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) := by
            have hcorr :
                Finset.sum (Finset.range (N + 1))
                    (fun k ↦ ((t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) / 2) =
                  (1 / 2 : ℝ) *
                    Finset.sum (Finset.range (N + 1))
                      (fun k ↦ (t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) := by
              calc
                Finset.sum (Finset.range (N + 1))
                    (fun k ↦ ((t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) / 2)
                    =
                      Finset.sum (Finset.range (N + 1))
                        (fun k ↦
                          (1 / 2 : ℝ) *
                            ((t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ))) := by
                              refine Finset.sum_congr rfl ?_
                              intro k hk
                              ring
                _ =
                    (1 / 2 : ℝ) *
                      Finset.sum (Finset.range (N + 1))
                        (fun k ↦ (t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) := by
                          rw [Finset.mul_sum]
            rw [hcorr]
  have hprefix_pos :
      0 < Finset.sum (Finset.range (N + 1)) (fun k ↦ t k) :=
    simplexPositiveStepsizePrefixSum_pos (n := n) h_traj N
  have hbest_weighted :
      (Finset.sum (Finset.range (N + 1)) (fun k ↦ t k)) *
          (best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt) ≤
        Finset.sum (Finset.range (N + 1)) (fun k ↦ t k * ((f (x k)).toReal - fOpt)) := by
    calc
      (Finset.sum (Finset.range (N + 1)) (fun k ↦ t k)) *
          (best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt)
        =
          Finset.sum (Finset.range (N + 1))
            (fun k ↦ t k * (best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt)) := by
              rw [Finset.sum_mul]
      _ ≤ Finset.sum (Finset.range (N + 1)) (fun k ↦ t k * ((f (x k)).toReal - fOpt)) := by
            refine Finset.sum_le_sum ?_
            intro k hk
            have hbest_le :
                best_achieved_function_value (fun y ↦ (f y).toReal) x N ≤
                  (f (x k)).toReal :=
              best_achieved_function_value_le_objective_value
                (fun y ↦ (f y).toReal) x N k hk
            exact
              mul_le_mul_of_nonneg_left
                (sub_le_sub_right hbest_le fOpt)
                (le_of_lt (h_traj.stepsize_pos k))
  have hmain :
      (Finset.sum (Finset.range (N + 1)) (fun k ↦ t k)) *
          (best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt) ≤
        B[negative_entropy_function n] xStar (x 0) +
          (1 / 2 : ℝ) *
            Finset.sum (Finset.range (N + 1))
              (fun k ↦ (t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) := by
    exact hbest_weighted.trans hweighted
  -- Divide by the strictly positive stepsize prefix sum to isolate the running-best gap.
  rw [le_div_iff₀ hprefix_pos]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hmain

/-- The simplex negative-entropy mirror-descent estimate before optimizing the constant
stepsize. If the chosen simplex mirror-descent trajectory starts at `x⁰ = (1 / n)e` and its
selected subgradients satisfy `‖g_k‖_∞ ≤ L_{f,∞}` on the first `N + 1` iterations, then the
running-best objective value gap is bounded by the fixed-iteration mirror-descent objective with
`Θ₀ = log n` and `σ = 1`. -/
theorem simplex_negative_entropy_best_value_gap_le_fixed_iteration_objective
    (hn : 0 < n) {f : EuclideanSpace ℝ (Fin n) → EReal} {XStar : Set (EuclideanSpace ℝ (Fin n))} {fOpt LfInf : ℝ}
    (h_problem : IsConstrainedConvexProblem f (toLp 2 '' standardSimplex ℝ (Fin n) : Set (EuclideanSpace ℝ (Fin n))) XStar fOpt)
    {x g : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (h_traj :
      ReasLib.Optimization.Algorithms.MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal)
        (fun y ↦ (negative_entropy_function n y).toReal)
        (toLp 2 '' standardSimplex ℝ (Fin n) : Set (EuclideanSpace ℝ (Fin n)))
        x
        g
        t)
    (hx0 : x 0 = (uniform_simplex_point hn : EuclideanSpace ℝ (Fin n)))
    {N : ℕ}
    (h_subgrad_bound :
      ∀ k : Fin (N + 1), ‖toLp ⊤ (fun i ↦ g k i)‖ ≤ LfInf) :
    best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt ≤
      fixed_iteration_objective
        (Real.log (n : ℝ))
        (LfInf ^ 2 / 2)
        (fun k : Fin (N + 1) ↦ t k) := by
  rcases h_problem.optimal_set_nonempty with ⟨xStar, hxStar⟩
  have hxStar_data :
      xStar ∈ toLp 2 '' standardSimplex ℝ (Fin n) ∧
        IsMinOn f (toLp 2 '' standardSimplex ℝ (Fin n) : Set (EuclideanSpace ℝ (Fin n))) xStar := by
    simpa [h_problem.optimal_set_eq] using hxStar
  have hprefix :=
    simplexNegativeEntropyBestGapLeWithNormCorrection
      (n := n) (hn := hn) (h_problem := h_problem)
      (h_traj := h_traj) (hx0 := hx0) hxStar N
  have hsum_pos :
      0 < Finset.sum (Finset.range (N + 1)) (fun k ↦ t k) :=
    simplexPositiveStepsizePrefixSum_pos (n := n) h_traj N
  have hdiam :
      B[negative_entropy_function n] xStar (x 0) ≤ Real.log (n : ℝ) := by
    -- The simplex entropy diameter at the uniform initialization is bounded by `log n`.
    rw [hx0]
    exact negative_entropy_bregman_le_log_of_mem_simplex hn hxStar_data.1
  have hcorr_sum_le :
      Finset.sum (Finset.range (N + 1))
          (fun k ↦ (t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) ≤
        Finset.sum (Finset.range (N + 1))
          (fun k ↦ (t k) ^ (2 : ℕ) * LfInf ^ (2 : ℕ)) := by
    -- Dominate each realized `ℓ_∞` correction by the prescribed prefix bound `LfInf²`.
    refine Finset.sum_le_sum ?_
    intro k hk
    have hk_bound : ‖toLp ⊤ (fun i ↦ g k i)‖ ≤ LfInf := by
      exact h_subgrad_bound ⟨k, by simpa using hk⟩
    have hsq_le : ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ) ≤ LfInf ^ (2 : ℕ) := by
      have hnorm_nonneg : 0 ≤ ‖toLp ⊤ (fun i ↦ g k i)‖ := norm_nonneg _
      have hLfInf_nonneg : 0 ≤ LfInf := le_trans hnorm_nonneg hk_bound
      nlinarith
    exact mul_le_mul_of_nonneg_left hsq_le (sq_nonneg (t k))
  have hcorr_le :
      (1 / 2 : ℝ) *
          Finset.sum (Finset.range (N + 1))
            (fun k ↦ (t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) ≤
        (LfInf ^ 2 / 2) *
          Finset.sum (Finset.range (N + 1)) (fun k ↦ (t k) ^ (2 : ℕ)) := by
    have hhalf_nonneg : 0 ≤ (1 / 2 : ℝ) := by norm_num
    calc
      (1 / 2 : ℝ) *
          Finset.sum (Finset.range (N + 1))
            (fun k ↦ (t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ))
        ≤
          (1 / 2 : ℝ) *
            Finset.sum (Finset.range (N + 1))
              (fun k ↦ (t k) ^ (2 : ℕ) * LfInf ^ (2 : ℕ)) := by
                exact mul_le_mul_of_nonneg_left hcorr_sum_le hhalf_nonneg
      _ =
          (1 / 2 : ℝ) *
            (Finset.sum (Finset.range (N + 1)) (fun k ↦ (t k) ^ (2 : ℕ)) * LfInf ^ (2 : ℕ)) := by
              rw [Finset.sum_mul]
      _ =
          (LfInf ^ 2 / 2) *
            Finset.sum (Finset.range (N + 1)) (fun k ↦ (t k) ^ (2 : ℕ)) := by
              ring
  have hnum_le :
      B[negative_entropy_function n] xStar (x 0) +
          (1 / 2 : ℝ) *
            Finset.sum (Finset.range (N + 1))
              (fun k ↦ (t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ)) ≤
        Real.log (n : ℝ) +
          (LfInf ^ 2 / 2) *
            Finset.sum (Finset.range (N + 1)) (fun k ↦ (t k) ^ (2 : ℕ)) := by
    exact add_le_add hdiam hcorr_le
  have hobjective :
      (Real.log (n : ℝ) +
          (LfInf ^ 2 / 2) *
            Finset.sum (Finset.range (N + 1)) (fun k ↦ (t k) ^ (2 : ℕ))) /
        Finset.sum (Finset.range (N + 1)) (fun k ↦ t k) =
      fixed_iteration_objective
        (Real.log (n : ℝ))
        (LfInf ^ 2 / 2)
        (fun k : Fin (N + 1) ↦ t k) := by
    have hsq :
        (∑ k : Fin (N + 1), t k ^ (2 : ℕ)) =
          Finset.sum (Finset.range (N + 1)) (fun k ↦ t k ^ (2 : ℕ)) := by
      simpa using (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ t k ^ (2 : ℕ)) (N + 1))
    have hsum :
        (∑ k : Fin (N + 1), t k) =
          Finset.sum (Finset.range (N + 1)) (fun k ↦ t k) := by
      simpa using (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ t k) (N + 1))
    rw [fixed_iteration_objective, hsq, hsum]
  -- Use the prefix estimate with the realized `ℓ_∞` correction,
  -- then dominate that correction using `LfInf²`.
  calc
    best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt
        ≤
          (B[negative_entropy_function n] xStar (x 0) +
              (1 / 2 : ℝ) *
                Finset.sum (Finset.range (N + 1))
                  (fun k ↦ (t k) ^ (2 : ℕ) * ‖toLp ⊤ (fun i ↦ g k i)‖ ^ (2 : ℕ))) /
            Finset.sum (Finset.range (N + 1)) (fun k ↦ t k) := hprefix
    _ ≤
        (Real.log (n : ℝ) +
            (LfInf ^ 2 / 2) *
              Finset.sum (Finset.range (N + 1)) (fun k ↦ (t k) ^ (2 : ℕ))) /
          Finset.sum (Finset.range (N + 1)) (fun k ↦ t k) := by
            exact div_le_div_of_nonneg_right hnum_le hsum_pos.le
    _ =
        fixed_iteration_objective
          (Real.log (n : ℝ))
          (LfInf ^ 2 / 2)
          (fun k : Fin (N + 1) ↦ t k) := hobjective

/-- For mirror descent on the unit simplex `Δ_n` with the `ℓ_1`
norm, negative entropy mirror map, uniform initialization `x⁰ = (1 / n)e`, and positive
sup-norm Lipschitz constant `L_{f,∞}`, the prescribed constant stepsizes give the
running-best objective value gap bound `√(2 log n) L_{f,∞} / √(N + 1)` when `1 < n`. -/
theorem simplex_negative_entropy_best_value_gap_le_non_euclidean_upper_bound
    {f : EuclideanSpace ℝ (Fin n) → EReal} {XStar : Set (EuclideanSpace ℝ (Fin n))} {fOpt : ℝ} {LfInf : PosReal}
    (h_problem : IsConstrainedConvexProblem f (toLp 2 '' standardSimplex ℝ (Fin n) : Set (EuclideanSpace ℝ (Fin n))) XStar fOpt)
    {x g : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (h_traj :
      ReasLib.Optimization.Algorithms.MirrorDescent.is_mirror_descent_trajectory
        (fun y ↦ (f y).toReal)
        (fun y ↦ (negative_entropy_function n y).toReal)
        (toLp 2 '' standardSimplex ℝ (Fin n) : Set (EuclideanSpace ℝ (Fin n)))
        x
        g
        t)
    {N : ℕ}
    (h_subgrad_bound :
      ∀ k : Fin (N + 1), ‖toLp ⊤ (fun i ↦ g k i)‖ ≤ (LfInf : ℝ))
    (hn : 1 < n)
    (hx0 : x 0 = (uniform_simplex_point (Nat.zero_lt_of_lt hn) : EuclideanSpace ℝ (Fin n)))
    (h_stepsize :
      ∀ k : Fin (N + 1),
        t k =
          Real.sqrt (2 * Real.log (n : ℝ)) /
            ((LfInf : ℝ) * Real.sqrt (N + 1 : ℝ))) :
    best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt ≤
      simplex_non_euclidean_upper_bound n LfInf N := by
  have hlog_pos : 0 < Real.log (n : ℝ) := by
    have hn_real : (1 : ℝ) < (n : ℝ) := by
      exact_mod_cast hn
    exact Real.log_pos hn_real
  have hsteps_eq :
      (fun k : Fin (N + 1) ↦ t k) =
        mirror_descent_textbook_stepsize (Real.log (n : ℝ)) (LfInf : ℝ) 1 N := by
    funext k
    rw [mirror_descent_textbook_stepsize_apply]
    simpa using h_stepsize k
  have hfixed :=
    simplex_negative_entropy_best_value_gap_le_fixed_iteration_objective
      (n := n) (hn := Nat.zero_lt_of_lt hn)
      (h_problem := h_problem) (h_traj := h_traj) (hx0 := hx0)
      (N := N) (h_subgrad_bound := h_subgrad_bound)
  have hobjective :
      fixed_iteration_objective
          (Real.log (n : ℝ))
          (((LfInf : ℝ) ^ 2) / 2)
          (fun k : Fin (N + 1) ↦ t k) =
        simplex_non_euclidean_upper_bound n LfInf N := by
    have hsqrt :
        Real.sqrt (2 * Real.log (n : ℝ)) =
          Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ)) := by
      rw [mul_comm, Real.sqrt_mul (le_of_lt hlog_pos), mul_comm]
    -- Evaluate the fixed-iteration objective at the prescribed constant steps.
    rw [hsteps_eq]
    calc
      fixed_iteration_objective
          (Real.log (n : ℝ))
          (((LfInf : ℝ) ^ 2) / 2)
          (mirror_descent_textbook_stepsize (Real.log (n : ℝ)) (LfInf : ℝ) 1 N)
          =
            (LfInf : ℝ) * (Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ))) /
              Real.sqrt (1 * (N + 1 : ℝ)) := by
                simpa using
                  (mirror_descent_optimal_constant_stepsize_minimizes_fixed_iteration_bound
                    (Real.log (n : ℝ)) (LfInf : ℝ) 1 N hlog_pos LfInf.2 (by norm_num)).2
      _ = simplex_non_euclidean_upper_bound n LfInf N := by
            rw [simplex_non_euclidean_upper_bound, hsqrt]
            ring_nf
  calc
    best_achieved_function_value (fun y ↦ (f y).toReal) x N - fOpt
        ≤
          fixed_iteration_objective
            (Real.log (n : ℝ))
            (((LfInf : ℝ) ^ 2) / 2)
            (fun k : Fin (N + 1) ↦ t k) := hfixed
    _ = simplex_non_euclidean_upper_bound n LfInf N := hobjective

end

/-- The efficiency ratio agrees with the quotient of the named non-Euclidean and Euclidean upper
bound constants. -/
theorem simplex_efficiency_ratio_eq_upper_bound_ratio
    (n : ℕ) (LfInf Lf2 : PosReal) (N : ℕ) :
    simplex_efficiency_ratio n LfInf Lf2 =
      simplex_non_euclidean_upper_bound n LfInf N /
        simplex_euclidean_upper_bound Lf2 N := by
  by_cases hlog : 0 ≤ Real.log (n : ℝ)
  · have hsqrt :
        Real.sqrt (2 * Real.log (n : ℝ)) =
          Real.sqrt 2 * Real.sqrt (Real.log (n : ℝ)) := by
      rw [mul_comm, Real.sqrt_mul hlog, mul_comm]
    have hsqrtN_ne : Real.sqrt (N + 1 : ℝ) ≠ 0 := by
      positivity
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by
      positivity
    have hLf2_ne : (Lf2 : ℝ) ≠ 0 := ne_of_gt Lf2.2
    -- Expand the three named constants and cancel the common positive factors.
    unfold simplex_efficiency_ratio simplex_non_euclidean_upper_bound simplex_euclidean_upper_bound
    rw [hsqrt]
    field_simp [hsqrtN_ne, hsqrt2_ne, hLf2_ne]
  · have hlog_nonpos : Real.log (n : ℝ) ≤ 0 := le_of_not_ge hlog
    have htwo_log_nonpos : 2 * Real.log (n : ℝ) ≤ 0 := by
      nlinarith
    -- If `log n ≤ 0`, both square-root numerators vanish and the identity is immediate.
    unfold simplex_efficiency_ratio simplex_non_euclidean_upper_bound simplex_euclidean_upper_bound
    simp [Real.sqrt_eq_zero_of_nonpos hlog_nonpos,
      Real.sqrt_eq_zero_of_nonpos htwo_log_nonpos]

/-- If the Euclidean and sup-norm Lipschitz constants
satisfy `L_{f,∞} ≤ L_{f,2} ≤ √n L_{f,∞}`, then the comparison ratio of the non-Euclidean and
Euclidean upper bounds lies between `√(log n) / √n` and `√(log n)`. -/
theorem simplex_efficiency_ratio_bounds
    (n : ℕ) (LfInf Lf2 : PosReal)
    (h_upper : (LfInf : ℝ) ≤ (Lf2 : ℝ))
    (h_lower : (Lf2 : ℝ) ≤ Real.sqrt (n : ℝ) * (LfInf : ℝ)) :
    Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ) ≤
      simplex_efficiency_ratio n LfInf Lf2 ∧
      simplex_efficiency_ratio n LfInf Lf2 ≤ Real.sqrt (Real.log (n : ℝ)) := by
  by_cases hlog : 0 ≤ Real.log (n : ℝ)
  · have hsqrt_log_nonneg : 0 ≤ Real.sqrt (Real.log (n : ℝ)) := Real.sqrt_nonneg _
    have hLf2_pos : 0 < (Lf2 : ℝ) := Lf2.2
    have hLfInf_pos : 0 < (LfInf : ℝ) := LfInf.2
    have hsqrt_n_pos : 0 < Real.sqrt (n : ℝ) := by
      by_contra hsqrt_n_not_pos
      have hsqrt_n_nonpos : Real.sqrt (n : ℝ) ≤ 0 := le_of_not_gt hsqrt_n_not_pos
      have hsqrt_n_eq_zero : Real.sqrt (n : ℝ) = 0 := by
        exact le_antisymm hsqrt_n_nonpos (Real.sqrt_nonneg _)
      have hLf2_nonpos : (Lf2 : ℝ) ≤ 0 := by
        simpa [hsqrt_n_eq_zero] using h_lower
      exact not_le_of_gt hLf2_pos hLf2_nonpos
    have hsqrt_n_ne : Real.sqrt (n : ℝ) ≠ 0 := hsqrt_n_pos.ne'
    have hLf2_ne : (Lf2 : ℝ) ≠ 0 := ne_of_gt hLf2_pos
    have hratio_lower :
        (1 : ℝ) / Real.sqrt (n : ℝ) ≤ (LfInf : ℝ) / Lf2 := by
      field_simp [hsqrt_n_ne, hLf2_ne]
      nlinarith [h_lower]
    have hratio_upper : (LfInf : ℝ) / Lf2 ≤ 1 := by
      field_simp [hLf2_ne]
      nlinarith [h_upper]
    constructor
    · have hmul := mul_le_mul_of_nonneg_left hratio_lower hsqrt_log_nonneg
      simpa [simplex_efficiency_ratio, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
        using hmul
    · have hmul := mul_le_mul_of_nonneg_left hratio_upper hsqrt_log_nonneg
      simpa [simplex_efficiency_ratio, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
        using hmul
  · have hlog_nonpos : Real.log (n : ℝ) ≤ 0 := le_of_not_ge hlog
    have hsqrt_log : Real.sqrt (Real.log (n : ℝ)) = 0 := by
      exact Real.sqrt_eq_zero_of_nonpos hlog_nonpos
    -- When `log n ≤ 0`, both comparison bounds collapse to the zero value of the ratio.
    constructor <;> simp [simplex_efficiency_ratio, hsqrt_log]
