/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.ParameterChoice
public import ReasLib.Analysis.InverseProblems.Tikhonov.PredictiveRisk
public import ReasLib.Analysis.SpecialFunctions.KernelMomentEvaluation
public import ReasLib.Optimization.Optimality.OptimalFamily
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Optimality of the Tikhonov predictive-risk benchmark

In the nonsaturated regime, the predictive-risk model balances a positive
power of the parameter against a negative power. At a positive solution of
the root equation, the objective at a scaled parameter factors into a
positive constant and a weighted arithmetic–geometric mean expression.
Equality occurs only at unit scale, so the root uniquely minimizes the
objective over positive parameters.

The explicit benchmark `TikhonovPredictiveRisk.betaPred` satisfies the root
equation and defines an optimal family at positive sample sizes. The
optimality statements also cover successor indexing. A family of positive
minimizers agrees eventually with the benchmark and is asymptotically optimal.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

namespace TikhonovPredictiveRisk

/-- The weighted-AM-GM bracket controlling the
normalized predictive objective is bounded below by `q`. -/
theorem predictiveObjectiveBracket_ge
    {p q t : ℝ}
    (h_p : 0 < p) (h_q : 1 < q) (h_t : 0 < t) :
    q ≤ t ^ ((q - 1) / p) + (q - 1) * t ^ (-(1 / p)) := by
  have hq_pos : 0 < q := by
    linarith
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hp_ne : p ≠ 0 := ne_of_gt h_p
  have hw :
      (1 / q) + ((q - 1) / q) = 1 := by
    field_simp [hq_ne]
    linarith
  have hgeom_one :
      (t ^ ((q - 1) / p)) ^ (1 / q) * (t ^ (-(1 / p))) ^ ((q - 1) / q) = 1 := by
    rw [← Real.rpow_mul h_t.le ((q - 1) / p) (1 / q)]
    rw [← Real.rpow_mul h_t.le (-(1 / p)) ((q - 1) / q)]
    rw [← Real.rpow_add h_t]
    have hexp :
        ((q - 1) / p) * (1 / q) + (-(1 / p)) * ((q - 1) / q) = 0 := by
      field_simp [hp_ne, hq_ne]
      ring
    rw [hexp, Real.rpow_zero]
  have hweighted :
      1 ≤
        (1 / q) * t ^ ((q - 1) / p) +
          ((q - 1) / q) * t ^ (-(1 / p)) := by
    have hgm :
        (t ^ ((q - 1) / p)) ^ (1 / q) * (t ^ (-(1 / p))) ^ ((q - 1) / q) ≤
          (1 / q) * t ^ ((q - 1) / p) + ((q - 1) / q) * t ^ (-(1 / p)) :=
      Real.geom_mean_le_arith_mean2_weighted
        (show 0 ≤ 1 / q by positivity)
        (show 0 ≤ (q - 1) / q by positivity)
        (show 0 ≤ t ^ ((q - 1) / p) by positivity)
        (show 0 ≤ t ^ (-(1 / p)) by positivity)
        hw
    calc
      1
          = (t ^ ((q - 1) / p)) ^ (1 / q) * (t ^ (-(1 / p))) ^ ((q - 1) / q) := by
              exact hgeom_one.symm
      _ ≤
          (1 / q) * t ^ ((q - 1) / p) +
            ((q - 1) / q) * t ^ (-(1 / p)) := hgm
  -- Multiply the weighted inequality by `q` to recover the normalized bracket.
  calc
    q = q * 1 := by ring
    _ ≤
        q *
          ((1 / q) * t ^ ((q - 1) / p) +
            ((q - 1) / q) * t ^ (-(1 / p))) :=
      mul_le_mul_of_nonneg_left hweighted (le_of_lt hq_pos)
    _ = t ^ ((q - 1) / p) + (q - 1) * t ^ (-(1 / p)) := by
      field_simp [hq_ne]

/-- Equality in the normalized predictive objective
bracket occurs exactly at `t = 1`. -/
theorem predictiveObjectiveBracket_eq_iff
    {p q t : ℝ}
    (h_p : 0 < p) (h_q : 1 < q) (h_t : 0 < t) :
    t ^ ((q - 1) / p) + (q - 1) * t ^ (-(1 / p)) = q ↔ t = 1 := by
  have hq_pos : 0 < q := by
    linarith
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hp_ne : p ≠ 0 := ne_of_gt h_p
  have hqp_ne : q / p ≠ 0 := div_ne_zero hq_ne hp_ne
  have hw1 : 0 < 1 / q := one_div_pos.mpr hq_pos
  have hw2 : 0 < (q - 1) / q := by
    exact div_pos (by linarith) hq_pos
  have hw :
      (1 / q) + ((q - 1) / q) = 1 := by
    field_simp [hq_ne]
    linarith
  have hgeom_one :
      (t ^ ((q - 1) / p)) ^ (1 / q) * (t ^ (-(1 / p))) ^ ((q - 1) / q) = 1 := by
    rw [← Real.rpow_mul h_t.le ((q - 1) / p) (1 / q)]
    rw [← Real.rpow_mul h_t.le (-(1 / p)) ((q - 1) / q)]
    rw [← Real.rpow_add h_t]
    have hexp :
        ((q - 1) / p) * (1 / q) + (-(1 / p)) * ((q - 1) / q) = 0 := by
      field_simp [hp_ne, hq_ne]
      ring
    rw [hexp, Real.rpow_zero]
  constructor
  · intro h_eq
    -- Convert the bracket equality to the weighted-AM-GM equality case.
    have hweighted_eq :
        (1 / q) * t ^ ((q - 1) / p) +
            ((q - 1) / q) * t ^ (-(1 / p)) = 1 := by
      calc
        (1 / q) * t ^ ((q - 1) / p) + ((q - 1) / q) * t ^ (-(1 / p))
            = (t ^ ((q - 1) / p) + (q - 1) * t ^ (-(1 / p))) / q := by
                field_simp [hq_ne]
        _ = q / q := by rw [h_eq]
        _ = 1 := by field_simp [hq_ne]
    have hab :
        t ^ ((q - 1) / p) = t ^ (-(1 / p)) := by
      refine
        (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos
          hw1 hw2 (by positivity) (by positivity) hw).mp ?_
      rw [hgeom_one, hweighted_eq]
    -- Collapse the two powers to `t ^ (q / p) = 1`, then use injectivity.
    have hpow_qp :
        t ^ (q / p) = 1 := by
      calc
        t ^ (q / p)
            = t ^ ((q - 1) / p) * t ^ (1 / p) := by
                rw [← Real.rpow_add h_t]
                congr 1
                ring
        _ = t ^ (-(1 / p)) * t ^ (1 / p) := by rw [hab]
        _ = t ^ (-(1 / p) + 1 / p) := by rw [← Real.rpow_add h_t]
        _ = 1 := by
              have hsum_zero : -(1 / p) + 1 / p = (0 : ℝ) := by ring_nf
              rw [hsum_zero, Real.rpow_zero]
    have ht_eq_one :
        t = (1 : ℝ) := by
      exact
        (Real.rpow_left_inj h_t.le (show 0 ≤ (1 : ℝ) by positivity) hqp_ne).mp
          (by simpa using hpow_qp)
    exact ht_eq_one
  · intro h_t_eq
    -- Substituting `t = 1` collapses both powers in the bracket.
    simp [h_t_eq]

/-- The predictive-risk coefficient `C₁` is positive
in the nonsaturated regime. -/
theorem predictiveRiskC1_pos
    (b c p q : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_nonsaturated : p - q > -1) :
    0 < predictiveRiskC1 b c p q := by
  have hpp : 0 < p := by
    linarith
  have h_s : 0 < (p - q) + 1 := by
    linarith
  have h_decay : 0 < 3 * p - (p - q) - 1 := by
    linarith
  rw [predictiveRiskC1_def]
  refine mul_pos (mul_pos h_b ?_) ?_
  · exact Real.rpow_pos_of_pos h_c _
  · exact KernelMoment.integral_pos_three hpp h_s h_decay

/-- The predictive-risk coefficient `C₂` is positive. -/
theorem predictiveRiskC2_pos
    (c p : ℝ)
    (h_c : 0 < c) (h_p : 1 < p) :
    0 < predictiveRiskC2 c p := by
  -- The variance coefficient uses the same positive `j = 3` kernel moment with
  -- the special exponent `s = p`.
  have hpp : 0 < p := by
    linarith
  have h_s : 0 < p + 1 := by
    linarith
  have h_decay : 0 < 3 * p - p - 1 := by
    linarith
  rw [predictiveRiskC2_def]
  refine mul_pos ?_ ?_
  · exact Real.rpow_pos_of_pos h_c _
  · exact KernelMoment.integral_pos_three hpp h_s h_decay

/-- The benchmark `β_pred` is positive for every
positive data size. -/
theorem betaPred_pos
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    (n : ℕ+) :
    0 < betaPred b c p q σ n := by
  -- Expand the closed form of `β_pred` and prove each positive factor
  -- separately.
  rw [betaPred_def, betaPredConstant_def]
  have hq1 : 0 < q - 1 := by
    linarith
  have hRatioPos :
      0 <
        predictiveRiskC2 c p / ((q - 1) * predictiveRiskC1 b c p q) := by
    exact div_pos
      (predictiveRiskC2_pos c p h_c h_p)
      (mul_pos hq1 (predictiveRiskC1_pos b c p q h_b h_c h_p h_q h_nonsaturated))
  have hSigmaDivPos : 0 < (σ ^ 2) / (n : ℝ) := by
    have hSigmaSq : 0 < σ ^ 2 := by
      nlinarith [sq_pos_of_pos h_σ]
    exact div_pos hSigmaSq (by exact_mod_cast n.2)
  exact mul_pos (Real.rpow_pos_of_pos hRatioPos _) (Real.rpow_pos_of_pos hSigmaDivPos _)

/-- The explicit benchmark `β_pred` satisfies the
displayed predictive root equation. -/
theorem betaPred_satisfiesRootEquation
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    (n : ℕ+) :
    BetaPredRootEquation b c p q σ n (betaPred b c p q σ n) := by
  exact betaPred_rootEquation b c p q σ
    (predictiveRiskC1_pos b c p q h_b h_c h_p h_q h_nonsaturated)
    (predictiveRiskC2_pos c p h_c h_p) (by linarith) h_q h_σ n

/-- Every positive solution of the predictive root
equation minimizes the predictive-risk objective on `Set.Ioi (0 : ℝ)`. -/
theorem objective_le_of_rootEquation
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_nonsaturated : p - q > -1)
    (n : ℕ+) {β α : ℝ}
    (hβ : 0 < β) (hα : 0 < α)
    (hroot : BetaPredRootEquation b c p q σ n β) :
    objective b c p q σ n β <= objective b c p q σ n α := by
  have hp_pos : 0 < p := by
    linarith
  have hpref_pos :
      0 < predictiveRiskC1 b c p q * β ^ ((q - 1) / p) := by
    exact mul_pos
      (predictiveRiskC1_pos b c p q h_b h_c h_p h_q h_nonsaturated)
      (Real.rpow_pos_of_pos hβ _)
  set t : ℝ := α / β
  have ht_pos : 0 < t := by
    dsimp [t]
    exact div_pos hα hβ
  have hα_eq : α = β * t := by
    dsimp [t]
    field_simp [hβ.ne']
  have hroot_scaled :
      predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) * β ^ (-(1 / p)) =
        (q - 1) * predictiveRiskC1 b c p q * β ^ ((q - 1) / p) := by
    rw [betaPredRootEquation_iff] at hroot
    calc
      predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) * β ^ (-(1 / p))
          = ((q - 1) * predictiveRiskC1 b c p q * β ^ (q / p)) * β ^ (-(1 / p)) := by
              rw [← hroot]
      _ = (q - 1) * predictiveRiskC1 b c p q * (β ^ (q / p) * β ^ (-(1 / p))) := by
            ring
      _ = (q - 1) * predictiveRiskC1 b c p q * β ^ ((q - 1) / p) := by
            rw [← Real.rpow_add hβ]
            congr 2
            ring
  have hobj_beta :
      objective b c p q σ n β =
        q * (predictiveRiskC1 b c p q * β ^ ((q - 1) / p)) := by
    -- Rewrite the benchmark objective using the root equation.
    rw [objective_def]
    calc
      predictiveRiskC1 b c p q * β ^ ((q - 1) / p) +
          predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) * β ^ (-(1 / p))
          =
            predictiveRiskC1 b c p q * β ^ ((q - 1) / p) +
              (q - 1) * predictiveRiskC1 b c p q * β ^ ((q - 1) / p) := by
                rw [hroot_scaled]
      _ = q * (predictiveRiskC1 b c p q * β ^ ((q - 1) / p)) := by
            ring
  have hobj_alpha :
      objective b c p q σ n α =
        (t ^ ((q - 1) / p) + (q - 1) * t ^ (-(1 / p))) *
          (predictiveRiskC1 b c p q * β ^ ((q - 1) / p)) := by
    -- Normalize `α` as `β * t` and factor out the same positive scalar.
    rw [objective_def, hα_eq]
    calc
      predictiveRiskC1 b c p q * (β * t) ^ ((q - 1) / p) +
          predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) * (β * t) ^ (-(1 / p))
          =
            predictiveRiskC1 b c p q *
                (β ^ ((q - 1) / p) * t ^ ((q - 1) / p)) +
              predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) *
                (β ^ (-(1 / p)) * t ^ (-(1 / p))) := by
                rw [Real.mul_rpow hβ.le ht_pos.le]
                rw [Real.mul_rpow hβ.le ht_pos.le]
      _ =
            predictiveRiskC1 b c p q * β ^ ((q - 1) / p) * t ^ ((q - 1) / p) +
              (predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) * β ^ (-(1 / p))) *
                t ^ (-(1 / p)) := by
                  ring
      _ =
            predictiveRiskC1 b c p q * β ^ ((q - 1) / p) * t ^ ((q - 1) / p) +
              ((q - 1) * predictiveRiskC1 b c p q * β ^ ((q - 1) / p)) *
                t ^ (-(1 / p)) := by
                  rw [hroot_scaled]
      _ =
            (t ^ ((q - 1) / p) + (q - 1) * t ^ (-(1 / p))) *
              (predictiveRiskC1 b c p q * β ^ ((q - 1) / p)) := by
                ring
  -- The remaining scalar inequality is exactly the weighted-AM-GM lower bound.
  rw [hobj_beta, hobj_alpha]
  exact mul_le_mul_of_nonneg_right
    (predictiveObjectiveBracket_ge hp_pos h_q ht_pos)
    (le_of_lt hpref_pos)

/-- Equality in the predictive-risk objective occurs
at a positive root of the benchmark equation only at that root. -/
theorem objective_eq_of_rootEquation_iff
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_nonsaturated : p - q > -1)
    (n : ℕ+) {β α : ℝ}
    (hβ : 0 < β) (hα : 0 < α)
    (hroot : BetaPredRootEquation b c p q σ n β) :
    objective b c p q σ n α = objective b c p q σ n β ↔ α = β := by
  have hp_pos : 0 < p := by
    linarith
  have hpref_pos :
      0 < predictiveRiskC1 b c p q * β ^ ((q - 1) / p) := by
    exact mul_pos
      (predictiveRiskC1_pos b c p q h_b h_c h_p h_q h_nonsaturated)
      (Real.rpow_pos_of_pos hβ _)
  set t : ℝ := α / β
  have ht_pos : 0 < t := by
    dsimp [t]
    exact div_pos hα hβ
  have hα_eq : α = β * t := by
    dsimp [t]
    field_simp [hβ.ne']
  have hroot_scaled :
      predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) * β ^ (-(1 / p)) =
        (q - 1) * predictiveRiskC1 b c p q * β ^ ((q - 1) / p) := by
    rw [betaPredRootEquation_iff] at hroot
    calc
      predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) * β ^ (-(1 / p))
          = ((q - 1) * predictiveRiskC1 b c p q * β ^ (q / p)) * β ^ (-(1 / p)) := by
              rw [← hroot]
      _ = (q - 1) * predictiveRiskC1 b c p q * (β ^ (q / p) * β ^ (-(1 / p))) := by
            ring
      _ = (q - 1) * predictiveRiskC1 b c p q * β ^ ((q - 1) / p) := by
            rw [← Real.rpow_add hβ]
            congr 2
            ring
  have hobj_beta :
      objective b c p q σ n β =
        q * (predictiveRiskC1 b c p q * β ^ ((q - 1) / p)) := by
    -- Reuse the root equation to simplify the benchmark value of the objective.
    rw [objective_def]
    calc
      predictiveRiskC1 b c p q * β ^ ((q - 1) / p) +
          predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) * β ^ (-(1 / p))
          =
            predictiveRiskC1 b c p q * β ^ ((q - 1) / p) +
              (q - 1) * predictiveRiskC1 b c p q * β ^ ((q - 1) / p) := by
                rw [hroot_scaled]
      _ = q * (predictiveRiskC1 b c p q * β ^ ((q - 1) / p)) := by
            ring
  have hobj_alpha :
      objective b c p q σ n α =
        (t ^ ((q - 1) / p) + (q - 1) * t ^ (-(1 / p))) *
          (predictiveRiskC1 b c p q * β ^ ((q - 1) / p)) := by
    -- Normalize `α = β * t` exactly as in the minimizer inequality proof.
    rw [objective_def, hα_eq]
    calc
      predictiveRiskC1 b c p q * (β * t) ^ ((q - 1) / p) +
          predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) * (β * t) ^ (-(1 / p))
          =
            predictiveRiskC1 b c p q *
                (β ^ ((q - 1) / p) * t ^ ((q - 1) / p)) +
              predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) *
                (β ^ (-(1 / p)) * t ^ (-(1 / p))) := by
                rw [Real.mul_rpow hβ.le ht_pos.le]
                rw [Real.mul_rpow hβ.le ht_pos.le]
      _ =
            predictiveRiskC1 b c p q * β ^ ((q - 1) / p) * t ^ ((q - 1) / p) +
              (predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) * β ^ (-(1 / p))) *
                t ^ (-(1 / p)) := by
                  ring
      _ =
            predictiveRiskC1 b c p q * β ^ ((q - 1) / p) * t ^ ((q - 1) / p) +
              ((q - 1) * predictiveRiskC1 b c p q * β ^ ((q - 1) / p)) *
                t ^ (-(1 / p)) := by
                  rw [hroot_scaled]
      _ =
            (t ^ ((q - 1) / p) + (q - 1) * t ^ (-(1 / p))) *
              (predictiveRiskC1 b c p q * β ^ ((q - 1) / p)) := by
                ring
  constructor
  · intro h_eq
    -- Cancel the shared positive factor and invoke the equality case of the
    -- weighted-AM-GM bracket.
    rw [hobj_alpha, hobj_beta] at h_eq
    have hbracket :
        t ^ ((q - 1) / p) + (q - 1) * t ^ (-(1 / p)) = q := by
      exact mul_right_cancel₀ hpref_pos.ne' h_eq
    have ht_eq_one :
        t = 1 := (predictiveObjectiveBracket_eq_iff hp_pos h_q ht_pos).mp hbracket
    calc
      α = β * t := hα_eq
      _ = β := by simp [ht_eq_one]
  · intro h_alpha_beta
    -- Substituting the unique minimizer back into the objective gives equality.
    simp [h_alpha_beta]

/-- For positive b, c and σ, p and q greater than one, and p - q > -1,
the benchmark β_pred is admissible and minimizes the power-law predictive-risk
objective on the positive reals at every positive sample size. -/
theorem betaPred_isOptimalFamily
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1) :
    ∀ n : ℕ+, betaPred b c p q σ n ∈ Set.Ioi (0 : ℝ) ∧
      IsMinOn (objective b c p q σ n) (Set.Ioi (0 : ℝ)) (betaPred b c p q σ n) := by
  intro n
  refine ⟨betaPred_pos b c p q σ h_b h_c h_p h_q h_σ h_nonsaturated n, ?_⟩
  -- The benchmark is admissible and the generic root-equation minimizer lemma
  -- handles every positive comparison point.
  rw [isMinOn_iff]
  intro α hα
  exact
    objective_le_of_rootEquation
      b c p q σ h_b h_c h_p h_q h_nonsaturated n
      (betaPred_pos b c p q σ h_b h_c h_p h_q h_σ h_nonsaturated n)
      hα
      (betaPred_satisfiesRootEquation b c p q σ h_b h_c h_p h_q h_σ h_nonsaturated n)

/-- The companion pointwise minimality statement for the positive-index
benchmark family `β_pred`. -/
theorem betaPred_isMinOn
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    (n : ℕ+) :
    IsMinOn (objective b c p q σ n) (Set.Ioi (0 : ℝ)) (betaPred b c p q σ n) :=
  (betaPred_isOptimalFamily b c p q σ h_b h_c h_p h_q h_σ h_nonsaturated n).2

/-- Successor-indexed admissibility and optimality for the predictive-risk
objective agree with admissibility and pointwise minimality at each positive sample size. -/
theorem isOptimalParameterFamily_succ_iff
    (b c p q σ : ℝ) {alphaP : ℕ → ℝ} :
    ((∀ n : ℕ, alphaP n.succ ∈ Set.Ioi (0 : ℝ)) ∧
      ParameterChoice.IsOptimalParameterFamily
        (fun n ↦ objective b c p q σ n.succ)
        (fun _ ↦ Set.Ioi (0 : ℝ))
        (fun n ↦ alphaP n.succ)) ↔
    ∀ n : ℕ+, alphaP n ∈ Set.Ioi (0 : ℝ) ∧
      IsMinOn (objective b c p q σ n) (Set.Ioi (0 : ℝ)) (alphaP n) := by
  exact ParameterChoice.isOptimalParameterFamily_succ_iff
    (objective b c p q σ) (fun _ ↦ Set.Ioi (0 : ℝ)) alphaP

/-- The `Nat.succ`-reindexed benchmark family `β_pred` stays in the admissible
positive parameter set. -/
theorem betaPred_mem_admissible_succ
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1) :
    ∀ n : ℕ, betaPred b c p q σ n.succ ∈ Set.Ioi (0 : ℝ) :=
  ((isOptimalParameterFamily_succ_iff b c p q σ).2
    (betaPred_isOptimalFamily b c p q σ h_b h_c h_p h_q h_σ h_nonsaturated)).1

/-- Reindexing the nonsaturated predictive benchmark by Nat.succ gives an
optimal family for the corresponding successor-indexed predictive-risk objectives. -/
theorem betaPred_isOptimalFamily_succ
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1) :
    ParameterChoice.IsOptimalParameterFamily
      (fun n ↦ objective b c p q σ n.succ)
      (fun _ ↦ Set.Ioi (0 : ℝ))
      (fun n ↦ betaPred b c p q σ n.succ) :=
  ((isOptimalParameterFamily_succ_iff b c p q σ).2
    (betaPred_isOptimalFamily b c p q σ h_b h_c h_p h_q h_σ h_nonsaturated)).2

/-- In the nonsaturated regime, any natural-indexed family of admissible
minimizers of predictive risk at all positive sample sizes is asymptotically
optimal relative to the root-equation benchmark β_pred. -/
theorem isAsymptoticallyOptimal_of_optimalFamily
    (b c p q σ : ℝ)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {alphaP : ℕ → ℝ}
    (h_alphaP :
      ∀ n : ℕ+, alphaP n ∈ Set.Ioi (0 : ℝ) ∧
        IsMinOn (objective b c p q σ n) (Set.Ioi (0 : ℝ)) (alphaP n)) :
    ParameterChoice.IsAsymptoticallyOptimal alphaP (betaPred b c p q σ) := by
  have h_eventually_eq :
      alphaP =ᶠ[Filter.atTop] betaPred b c p q σ := by
    -- Compare the two positive minimizers at each sufficiently large natural
    -- number, then use the root-equation uniqueness lemma.
    refine Filter.eventually_atTop.2 ?_
    refine ⟨1, ?_⟩
    intro n hn
    have hn_pos : 0 < n := by
      exact lt_of_lt_of_le Nat.zero_lt_one hn
    let npos : ℕ+ := ⟨n, hn_pos⟩
    have h_alpha_mem : alphaP npos ∈ Set.Ioi (0 : ℝ) := (h_alphaP npos).1
    have h_beta_mem :
        betaPred b c p q σ npos ∈ Set.Ioi (0 : ℝ) :=
      betaPred_pos b c p q σ h_b h_c h_p h_q h_σ h_nonsaturated npos
    have h_eq_obj :
        objective b c p q σ npos (alphaP npos) =
          objective b c p q σ npos (betaPred b c p q σ npos) := by
      have hAlphaMin := (h_alphaP npos).2
      rw [isMinOn_iff] at hAlphaMin
      have hBetaMin :=
        betaPred_isMinOn b c p q σ h_b h_c h_p h_q h_σ h_nonsaturated npos
      rw [isMinOn_iff] at hBetaMin
      apply le_antisymm
      · exact hAlphaMin (betaPred b c p q σ npos) h_beta_mem
      · exact hBetaMin (alphaP npos) h_alpha_mem
    have h_eq_point :
        alphaP npos = betaPred b c p q σ npos := by
      exact
        (objective_eq_of_rootEquation_iff
          b c p q σ h_b h_c h_p h_q h_nonsaturated npos
          (betaPred_pos b c p q σ h_b h_c h_p h_q h_σ h_nonsaturated npos)
          h_alpha_mem
          (betaPred_satisfiesRootEquation
            b c p q σ h_b h_c h_p h_q h_σ h_nonsaturated npos)).mp
          h_eq_obj
    simpa [npos] using h_eq_point
  exact ParameterChoice.IsAsymptoticallyOptimal.of_isEquivalent h_eventually_eq.isEquivalent

section

variable (b c p q σ : ℝ)

/-- Every positive minimizer of the nonsaturated predictive proxy at sample size
`n.succ` equals the predictive benchmark at that size. -/
lemma optimalFamily_eq_betaPredSucc
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {alphaPred : ℕ → ℝ}
    (h_alphaPred_pos : ∀ n, alphaPred n ∈ Set.Ioi (0 : ℝ))
    (h_alphaPred :
      ParameterChoice.IsOptimalParameterFamily
        (fun n ↦ TikhonovPredictiveRisk.objective b c p q σ n.succ)
        (fun _ ↦ Set.Ioi (0 : ℝ))
        alphaPred) :
    ∀ n, alphaPred n = TikhonovPredictiveRisk.betaPred b c p q σ n.succ := by
  have h_alphaPred_min :=
    (ParameterChoice.isOptimalParameterFamily_iff
      (fun n ↦ TikhonovPredictiveRisk.objective b c p q σ n.succ)
      (fun _ ↦ Set.Ioi (0 : ℝ))
      alphaPred).1 h_alphaPred
  intro n
  let npos : ℕ+ := ⟨n.succ, Nat.succ_pos n⟩
  have h_alpha_mem : 0 < alphaPred n := h_alphaPred_pos n
  have h_beta_mem :
      0 < TikhonovPredictiveRisk.betaPred b c p q σ npos :=
    betaPred_pos b c p q σ h_b h_c h_p h_q h_σ h_nonsaturated npos
  have h_beta_root :
      TikhonovPredictiveRisk.BetaPredRootEquation b c p q σ npos
        (TikhonovPredictiveRisk.betaPred b c p q σ npos) :=
    TikhonovPredictiveRisk.betaPred_satisfiesRootEquation
      b c p q σ h_b h_c h_p h_q h_σ h_nonsaturated npos
  have h_beta_min :
      IsMinOn
        (TikhonovPredictiveRisk.objective b c p q σ n.succ)
        (Set.Ioi (0 : ℝ))
        (TikhonovPredictiveRisk.betaPred b c p q σ n.succ) :=
    TikhonovPredictiveRisk.betaPred_isMinOn b c p q σ
      h_b h_c h_p h_q h_σ h_nonsaturated npos
  have h_eq_obj :
      TikhonovPredictiveRisk.objective b c p q σ n.succ (alphaPred n) =
        TikhonovPredictiveRisk.objective b c p q σ n.succ
          (TikhonovPredictiveRisk.betaPred b c p q σ n.succ) := by
    have h_alpha_min_n := h_alphaPred_min n
    rw [isMinOn_iff] at h_alpha_min_n h_beta_min
    apply le_antisymm
    · exact h_alpha_min_n _ h_beta_mem
    · exact h_beta_min _ h_alpha_mem
  have h_eq_point :
      alphaPred n = TikhonovPredictiveRisk.betaPred b c p q σ npos := by
    exact
      (objective_eq_of_rootEquation_iff
        b c p q σ h_b h_c h_p h_q h_nonsaturated npos h_beta_mem h_alpha_mem
        h_beta_root).mp
        h_eq_obj
  simpa [npos] using h_eq_point

/-- On the fixed `t * β_pred` scale, the predictive
objective factors into the weighted bracket times the positive root
value at `β_pred`. -/
lemma objective_atScaledBeta_eq_bracket_mul_rootValue
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    TikhonovPredictiveRisk.objective b c p q σ n.succ
        (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ) =
      (t ^ ((q - 1) / p) + (q - 1) * t ^ (-(1 / p))) *
        (TikhonovPredictiveRisk.predictiveRiskC1 b c p q *
          (TikhonovPredictiveRisk.betaPred b c p q σ n.succ) ^ ((q - 1) / p)) := by
  let β := TikhonovPredictiveRisk.betaPred b c p q σ n.succ
  have hβ_pos : 0 < β := by
    -- The predictive benchmark stays in the positive admissible region.
    dsimp [β]
    exact
      betaPred_pos b c p q σ h_b h_c h_p h_q h_σ h_nonsaturated
        ⟨n.succ, Nat.succ_pos n⟩
  let npos : ℕ+ := ⟨n.succ, Nat.succ_pos n⟩
  have hroot :
      TikhonovPredictiveRisk.BetaPredRootEquation b c p q σ n.succ β := by
    -- Use the earlier benchmark root equation at the shifted positive size `n.succ`.
    dsimp [β, npos]
    exact
      TikhonovPredictiveRisk.betaPred_satisfiesRootEquation
        b c p q σ h_b h_c h_p h_q h_σ h_nonsaturated npos
  have hroot_scaled :
      TikhonovPredictiveRisk.predictiveRiskC2 c p * ((σ ^ 2) / (n.succ : ℝ)) * β ^ (-(1 / p)) =
        (q - 1) * TikhonovPredictiveRisk.predictiveRiskC1 b c p q * β ^ ((q - 1) / p) := by
    -- Rewrite the benchmark root equation so the variance term is ready to factor.
    rw [TikhonovPredictiveRisk.betaPredRootEquation_iff] at hroot
    calc
      TikhonovPredictiveRisk.predictiveRiskC2 c p * ((σ ^ 2) / (n.succ : ℝ)) * β ^ (-(1 / p))
          =
            ((q - 1) * TikhonovPredictiveRisk.predictiveRiskC1 b c p q * β ^ (q / p)) *
              β ^ (-(1 / p)) := by
                rw [← hroot]
      _ =
            (q - 1) * TikhonovPredictiveRisk.predictiveRiskC1 b c p q *
              (β ^ (q / p) * β ^ (-(1 / p))) := by
                ring
      _ =
            (q - 1) * TikhonovPredictiveRisk.predictiveRiskC1 b c p q *
              β ^ ((q - 1) / p) := by
                rw [← Real.rpow_add hβ_pos]
                congr 2
                ring
  -- Rewrite the scaled objective at `α = t * β_pred` and factor out the positive root value.
  rw [TikhonovPredictiveRisk.objective_def]
  calc
    TikhonovPredictiveRisk.predictiveRiskC1 b c p q * (t * β) ^ ((q - 1) / p) +
        TikhonovPredictiveRisk.predictiveRiskC2 c p * ((σ ^ 2) / (n.succ : ℝ)) *
          (t * β) ^ (-(1 / p))
        =
      TikhonovPredictiveRisk.predictiveRiskC1 b c p q *
          (β ^ ((q - 1) / p) * t ^ ((q - 1) / p)) +
        TikhonovPredictiveRisk.predictiveRiskC2 c p * ((σ ^ 2) / (n.succ : ℝ)) *
          (β ^ (-(1 / p)) * t ^ (-(1 / p))) := by
            rw [show t * β = β * t by ring]
            rw [Real.mul_rpow hβ_pos.le h_t.le]
            rw [Real.mul_rpow hβ_pos.le h_t.le]
    _ =
      TikhonovPredictiveRisk.predictiveRiskC1 b c p q * β ^ ((q - 1) / p) *
          t ^ ((q - 1) / p) +
        (TikhonovPredictiveRisk.predictiveRiskC2 c p * ((σ ^ 2) / (n.succ : ℝ)) *
          β ^ (-(1 / p))) * t ^ (-(1 / p)) := by
            ring
    _ =
      TikhonovPredictiveRisk.predictiveRiskC1 b c p q * β ^ ((q - 1) / p) *
          t ^ ((q - 1) / p) +
        ((q - 1) * TikhonovPredictiveRisk.predictiveRiskC1 b c p q *
          β ^ ((q - 1) / p)) * t ^ (-(1 / p)) := by
            rw [hroot_scaled]
    _ =
      (t ^ ((q - 1) / p) + (q - 1) * t ^ (-(1 / p))) *
        (TikhonovPredictiveRisk.predictiveRiskC1 b c p q * β ^ ((q - 1) / p)) := by
            ring

/-- At the predictive benchmark itself, the weighted
bracket collapses to `q`. -/
lemma objective_atBetaPred_eq_q_mul_rootValue
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    (n : ℕ) :
    TikhonovPredictiveRisk.objective b c p q σ n.succ
        (TikhonovPredictiveRisk.betaPred b c p q σ n.succ) =
      q *
        (TikhonovPredictiveRisk.predictiveRiskC1 b c p q *
          (TikhonovPredictiveRisk.betaPred b c p q σ n.succ) ^ ((q - 1) / p)) := by
  -- Specialize the fixed-scale factorization to `t = 1`.
  simpa using
    objective_atScaledBeta_eq_bracket_mul_rootValue
      (b := b) (c := c) (p := p) (q := q) (σ := σ)
      h_b h_c h_p h_q h_σ h_nonsaturated (t := 1) (by positivity) n

/-- Every fixed positive scale `t ≠ 1` is strictly
worse than `β_pred` for the predictive objective. -/
lemma objective_atBetaPred_lt_atScaledBeta
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {t : ℝ} (h_t : 0 < t) (h_t_ne : t ≠ 1) (n : ℕ) :
    TikhonovPredictiveRisk.objective b c p q σ n.succ
        (TikhonovPredictiveRisk.betaPred b c p q σ n.succ) <
      TikhonovPredictiveRisk.objective b c p q σ n.succ
        (t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ) := by
  let β := TikhonovPredictiveRisk.betaPred b c p q σ n.succ
  let pref :=
    TikhonovPredictiveRisk.predictiveRiskC1 b c p q * β ^ ((q - 1) / p)
  have hp_pos : 0 < p := by
    linarith
  have hβ_pos : 0 < β := by
    -- The predictive benchmark remains positive at every shifted size `n.succ`.
    dsimp [β]
    exact
      betaPred_pos b c p q σ h_b h_c h_p h_q h_σ h_nonsaturated
        ⟨n.succ, Nat.succ_pos n⟩
  have hpref_pos : 0 < pref := by
    -- The common factor in both fixed-scale objective values is strictly positive.
    dsimp [pref]
    exact mul_pos
      (predictiveRiskC1_pos b c p q h_b h_c h_p h_q h_nonsaturated)
      (Real.rpow_pos_of_pos hβ_pos _)
  have hbracket_ge :
      q ≤ t ^ ((q - 1) / p) + (q - 1) * t ^ (-(1 / p)) :=
    predictiveObjectiveBracket_ge hp_pos h_q h_t
  have hbracket_ne :
      t ^ ((q - 1) / p) + (q - 1) * t ^ (-(1 / p)) ≠ q := by
    -- Equality in the weighted bracket would force the excluded scale `t = 1`.
    intro h_eq
    exact h_t_ne ((predictiveObjectiveBracket_eq_iff hp_pos h_q h_t).mp h_eq)
  have hbracket_gt :
      q < t ^ ((q - 1) / p) + (q - 1) * t ^ (-(1 / p)) :=
    lt_of_le_of_ne hbracket_ge (by
      intro h_eq
      exact hbracket_ne h_eq.symm)
  -- Compare the benchmark value and the fixed-scale value after factoring out
  -- the same positive root term.
  rw [objective_atBetaPred_eq_q_mul_rootValue
    (b := b) (c := c) (p := p) (q := q) (σ := σ)
    h_b h_c h_p h_q h_σ h_nonsaturated n]
  rw [objective_atScaledBeta_eq_bracket_mul_rootValue
    (b := b) (c := c) (p := p) (q := q) (σ := σ)
    h_b h_c h_p h_q h_σ h_nonsaturated h_t n]
  exact mul_lt_mul_of_pos_right hbracket_gt hpref_pos

/-- The predictive benchmark scale
`t * β_pred(n.succ)` is always a positive admissible parameter. -/
lemma scaledBetaPred_pos
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_nonsaturated : p - q > -1)
    {t : ℝ} (h_t : 0 < t) (n : ℕ) :
    0 <
      t * TikhonovPredictiveRisk.betaPred b c p q σ n.succ := by
  -- The scaled parameter is a product of the positive scale `t` and the
  -- positive predictive benchmark `β_pred`.
  exact mul_pos h_t
    (betaPred_pos b c p q σ h_b h_c h_p h_q h_σ h_nonsaturated
      ⟨n.succ, Nat.succ_pos n⟩)

end

end TikhonovPredictiveRisk
