/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Cauchy products of real series

Mertens' theorem identifies the sum of a Cauchy product with the product of
the two sums when both series converge and at least one converges absolutely.
The alternating sequence `(-1)^n / √(n + 1)` gives a counterexample when
multiplied by itself. The convolution terms have magnitude at least one.

For real power series, `Real.cauchyProductCoeff` gives the coefficient
convolution. The convolution of the evaluated monomials factors out the
common power, yielding a product formula for summable monomial sequences.

## References

* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Chapter 2, Section 2.6.
-/

@[expose] public section

open scoped BigOperators Topology

namespace Real

/-- The Cauchy product of the sequence `(-1)^n / √(n + 1)` with itself is not summable. -/
lemma cauchy_product_conditional_diverges :
    let a : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / Real.sqrt (n + 1)
    let c : ℕ → ℝ := fun n =>
      (Finset.range (n + 1)).sum fun i => a i * a (n - i)
    ¬ Summable c := by
  classical
  dsimp
  set a : ℕ → ℝ := fun n => (-1 : ℝ) ^ n / Real.sqrt (n + 1) with ha
  set c : ℕ → ℝ :=
    fun n => (Finset.range (n + 1)).sum fun i => a i * a (n - i) with hc
  change ¬ Summable c
  have hc_formula :
      ∀ n,
        c n =
          (-1 : ℝ) ^ n *
            (Finset.range (n + 1)).sum
              (fun i => (1 / Real.sqrt (i + 1)) * (1 / Real.sqrt (n - i + 1))) := by
    intro n
    classical
    unfold c
    calc
      (Finset.range (n + 1)).sum (fun i => a i * a (n - i))
          =
            (Finset.range (n + 1)).sum
              (fun i =>
                (-1 : ℝ) ^ n *
                  ((1 / Real.sqrt (i + 1)) * (1 / Real.sqrt (n - i + 1)))) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hle : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
            have hpows :
                (-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - i) = (-1 : ℝ) ^ n := by
              have hsum : i + (n - i) = n := Nat.add_sub_cancel' hle
              calc
                (-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - i)
                    = (-1 : ℝ) ^ (i + (n - i)) := by
                      simp [pow_add]
                _ = (-1 : ℝ) ^ n := by simp [hsum]
            have hcalc :
                a i * a (n - i) =
                  (-1 : ℝ) ^ i * (-1 : ℝ) ^ (n - i) *
                    ((1 / Real.sqrt (i + 1)) * (1 / Real.sqrt (n - i + 1))) := by
              simp [a, div_eq_mul_inv, Nat.cast_sub hle, sub_eq_add_neg, add_assoc,
                mul_left_comm, mul_assoc]
            have hcalc' :
                a i * a (n - i) =
                  (-1 : ℝ) ^ n *
                    ((1 / Real.sqrt (i + 1)) * (1 / Real.sqrt (n - i + 1))) := by
              simpa [hpows] using hcalc
            exact hcalc'
      _ =
          (-1 : ℝ) ^ n *
            (Finset.range (n + 1)).sum
              (fun i => (1 / Real.sqrt (i + 1)) * (1 / Real.sqrt (n - i + 1))) := by
            simp [Finset.mul_sum]
  -- absolute value of `c n`
  have hc_abs :
      ∀ n,
        |c n| =
          (Finset.range (n + 1)).sum
            (fun i => (1 / Real.sqrt (i + 1)) * (1 / Real.sqrt (n - i + 1))) := by
    intro n
    have hpos_sum :
        0 ≤
          (Finset.range (n + 1)).sum
            (fun i => (1 / Real.sqrt (i + 1)) * (1 / Real.sqrt (n - i + 1))) := by
      refine Finset.sum_nonneg ?_
      intro i hi
      have h1 : 0 ≤ (Real.sqrt (i + 1)) := Real.sqrt_nonneg _
      have h2 : 0 ≤ (Real.sqrt (n - i + 1)) := Real.sqrt_nonneg _
      have h1' : 0 ≤ 1 / Real.sqrt (i + 1) := one_div_nonneg.mpr h1
      have h2' : 0 ≤ 1 / Real.sqrt (n - i + 1) := one_div_nonneg.mpr h2
      nlinarith
    have hpos_sum' :
        0 ≤
          (Finset.range (n + 1)).sum
            (fun i =>
              (Real.sqrt (i + 1))⁻¹ * (Real.sqrt (n - i + 1))⁻¹) := by
      simpa [one_div] using hpos_sum
    have hcf := hc_formula n
    calc
      |c n| =
          |(-1 : ℝ) ^ n *
              (Finset.range (n + 1)).sum
                (fun i =>
                  (1 / Real.sqrt (i + 1)) * (1 / Real.sqrt (n - i + 1)))| := by
            simp [hcf]
      _ =
          |(-1 : ℝ) ^ n|
              *
                (Finset.range (n + 1)).sum
                  (fun i =>
                    (1 / Real.sqrt (i + 1)) * (1 / Real.sqrt (n - i + 1))) := by
            simp [abs_mul, abs_of_nonneg hpos_sum']
      _ =
          (Finset.range (n + 1)).sum
            (fun i => (1 / Real.sqrt (i + 1)) * (1 / Real.sqrt (n - i + 1))) := by
            simp
  -- estimate each summand from below
  have hterm :
      ∀ {n i : ℕ}, i < n + 1 →
        (1 / Real.sqrt (i + 1)) * (1 / Real.sqrt (n - i + 1)) ≥ 1 / (n + 1 : ℝ) := by
    intro n i hi
    have hi_le : i ≤ n := Nat.le_of_lt_succ hi
    have hle1 : (i + 1 : ℝ) ≤ n + 1 := by exact_mod_cast Nat.succ_le_succ hi_le
    have hle2 : (n - i + 1 : ℝ) ≤ n + 1 := by
      exact_mod_cast Nat.succ_le_succ (Nat.sub_le _ _)
    have hpos : 0 < (n + 1 : ℝ) := by exact_mod_cast Nat.succ_pos n
    have hpos1 : 0 < Real.sqrt (i + 1) := by
      have : 0 < (i + 1 : ℝ) := by nlinarith
      exact Real.sqrt_pos.2 this
    have hpos2 : 0 < Real.sqrt (n - i + 1) := by
      have : 0 < (n - i + 1 : ℝ) := by nlinarith
      exact Real.sqrt_pos.2 this
    have hle_sqrt1 : Real.sqrt (i + 1) ≤ Real.sqrt (n + 1) :=
      Real.sqrt_le_sqrt hle1
    have hle_sqrt2 : Real.sqrt (n - i + 1) ≤ Real.sqrt (n + 1) :=
      Real.sqrt_le_sqrt hle2
    have hge1 :
        1 / Real.sqrt (n + 1) ≤ 1 / Real.sqrt (i + 1) :=
      one_div_le_one_div_of_le hpos1 hle_sqrt1
    have hge2 :
        1 / Real.sqrt (n + 1) ≤ 1 / Real.sqrt (n - i + 1) :=
      one_div_le_one_div_of_le hpos2 hle_sqrt2
    have hge_prod :
        (1 / Real.sqrt (n + 1)) * (1 / Real.sqrt (n + 1)) ≤
          (1 / Real.sqrt (i + 1)) * (1 / Real.sqrt (n - i + 1)) := by
      have hnonneg_c : 0 ≤ 1 / Real.sqrt (n + 1) := by positivity
      have hnonneg_b : 0 ≤ 1 / Real.sqrt (i + 1) := by positivity
      have h := mul_le_mul hge1 hge2 hnonneg_c hnonneg_b
      simpa [pow_two] using h
    have htarget :
        (1 / Real.sqrt (n + 1)) * (1 / Real.sqrt (n + 1)) = 1 / (n + 1 : ℝ) := by
      have hnonneg : 0 ≤ (n + 1 : ℝ) := by nlinarith
      have hsq : (Real.sqrt (n + 1)) ^ 2 = (n + 1 : ℝ) := by
        simpa [pow_two] using (Real.sq_sqrt hnonneg)
      have hpos : Real.sqrt (n + 1) ≠ 0 := by
        have : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.2 (by nlinarith)
        exact ne_of_gt this
      calc
        (1 / Real.sqrt (n + 1)) * (1 / Real.sqrt (n + 1))
            = 1 / ((Real.sqrt (n + 1)) ^ 2) := by
              field_simp [hpos, pow_two]
        _ = 1 / (n + 1 : ℝ) := by simp [hsq]
    have hprod_ge' :
        (1 / (n + 1 : ℝ)) ≤
          (1 / Real.sqrt (i + 1)) * (1 / Real.sqrt (n - i + 1)) := by
      linarith [hge_prod, htarget]
    exact hprod_ge'
  -- lower bound for `|c n|`
  have habs_ge_one : ∀ n, (1 : ℝ) ≤ |c n| := by
    intro n
    have hbound :
        (Finset.range (n + 1)).sum (fun _ => (1 : ℝ) / (n + 1)) ≤
          (Finset.range (n + 1)).sum
            (fun i =>
              (1 / Real.sqrt (i + 1)) * (1 / Real.sqrt (n - i + 1))) :=
      Finset.sum_le_sum (fun i hi => by
        have hi' : i < n + 1 := Finset.mem_range.mp hi
        have h := hterm (n := n) (i := i) hi'
        linarith)
    have hconst :
        (Finset.range (n + 1)).sum (fun _ => (1 : ℝ) / (n + 1)) =
          (n + 1 : ℝ) * (1 / (n + 1 : ℝ)) := by
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul, one_div]
    have hsum_ge :
        (1 : ℝ) ≤
          (Finset.range (n + 1)).sum
            (fun i =>
              (1 / Real.sqrt (i + 1)) * (1 / Real.sqrt (n - i + 1))) := by
      have hne : (n + 1 : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hconst_one : (n + 1 : ℝ) * (1 / (n + 1 : ℝ)) = 1 := by
        field_simp [hne]
      linarith [hbound, hconst, hconst_one]
    simpa [hc_abs n] using hsum_ge
  -- conclude by contradiction with the necessary condition for summability
  have h_not_tendsto :
      ¬ Filter.Tendsto c Filter.atTop (𝓝 (0 : ℝ)) := by
    intro hlim
    have hlim_abs : Filter.Tendsto (fun n => |c n|) Filter.atTop (𝓝 (0 : ℝ)) := by
      simpa using hlim.abs
    have hsmall : ∀ᶠ n in Filter.atTop, |c n| < (1 : ℝ) / 2 := by
      have hpos : (0 : ℝ) < (1 : ℝ) / 2 := by norm_num
      have hmem :
          {x : ℝ | dist x 0 < (1 : ℝ) / 2} ∈ 𝓝 (0 : ℝ) := by
        simpa [Metric.ball, Real.dist_eq, one_div] using
          (Metric.ball_mem_nhds (0 : ℝ) hpos)
      have hpre :=
        (Filter.tendsto_def.1 hlim_abs)
          {x : ℝ | dist x 0 < (1 : ℝ) / 2} hmem
      refine Filter.Eventually.mono hpre ?_
      intro n hn
      simpa [Real.dist_eq, one_div] using hn
    rcases (Filter.eventually_atTop.1 hsmall) with ⟨N, hN⟩
    have hge := habs_ge_one N
    have hlt := hN N le_rfl
    linarith
  -- a summable series must tend to zero
  intro hsum
  exact h_not_tendsto (hsum.tendsto_atTop_zero)


/-- The Cauchy product of two summable real series is summable when one converges absolutely. -/
theorem mertens_convolution {a b : ℕ → ℝ}
    (ha : Summable a) (hb : Summable b)
    (habs : Summable (fun n => ‖a n‖) ∨ Summable (fun n => ‖b n‖)) :
    Summable (fun n : ℕ => (Finset.range (n + 1)).sum fun i => a i * b (n - i)) ∧
      tsum (fun n : ℕ => (Finset.range (n + 1)).sum fun i => a i * b (n - i)) = tsum a * tsum b := by
  have ha_abs : Summable (fun n => ‖a n‖) := Or.elim habs (fun h => h) (fun _ => by exact ha.norm)
  have hb_abs : Summable (fun n => ‖b n‖) := Or.elim habs (fun _ => by exact hb.norm) (fun h => h)
  refine ⟨summable_sum_mul_range_of_summable_norm' ha_abs ha hb_abs hb, ?_⟩
  exact (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm' ha_abs ha hb_abs hb).symm

/-- The Cauchy-product coefficient sequence attached to `c, d : ℕ → ℝ`. -/
def cauchyProductCoeff (c d : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), c m * d (n - m)

/-- The finite convolution of monomial terms equals the convolution coefficient times the common power. -/
lemma cauchyProductCoeff_mul_pow
    (c d : ℕ → ℝ) (t : ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1),
        (c k * t ^ k) * (d (n - k) * t ^ (n - k))) =
      cauchyProductCoeff c d n * t ^ n := by
  calc
    (∑ k ∈ Finset.range (n + 1),
        (c k * t ^ k) * (d (n - k) * t ^ (n - k)))
        = ∑ k ∈ Finset.range (n + 1), (c k * d (n - k)) * t ^ n := by
            refine Finset.sum_congr rfl ?_
            intro k hk
            have hk_le : k ≤ n := by
              exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            calc
              (c k * t ^ k) * (d (n - k) * t ^ (n - k))
                  = (c k * d (n - k)) * (t ^ k * t ^ (n - k)) := by ring
              _ = (c k * d (n - k)) * t ^ (k + (n - k)) := by
                    simp [pow_add]
              _ = (c k * d (n - k)) * t ^ n := by
                    simp [Nat.add_sub_of_le hk_le]
    _ = (∑ k ∈ Finset.range (n + 1), c k * d (n - k)) * t ^ n := by
          rw [Finset.sum_mul]
    _ = cauchyProductCoeff c d n * t ^ n := by
          simp [cauchyProductCoeff]

/-- The power series with Cauchy-product coefficients sums to the product of the two sums when both monomial sequences are summable. -/
theorem hasSum_cauchyProduct_mul_pow (c d : ℕ → ℝ) (t : ℝ)
    (hc : Summable (fun n : ℕ => c n * t ^ n))
    (hd : Summable (fun n : ℕ => d n * t ^ n)) :
    HasSum (fun n : ℕ => cauchyProductCoeff c d n * t ^ n)
      ((∑' n : ℕ, c n * t ^ n) * (∑' n : ℕ, d n * t ^ n)) := by
  simpa only [cauchyProductCoeff_mul_pow] using
    hasSum_sum_range_mul_of_summable_norm hc.norm hd.norm

end Real
