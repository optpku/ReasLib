/-
Source: https://github.com/ShangtongZhang/rl-theory-in-lean
See LICENSES/LeanRLTheory.LICENSE for the MIT terms.
Integration reference: https://github.com/optpku/ReasBook
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Copyright (c) 2026 Terence Tao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The natural absolute-power derivative proofs are released under the MIT license
as described in LICENSES/LeanRLTheory.LICENSE.
SPDX-FileCopyrightText: 2025 Shangtong Zhang <shangtong.zhang.cs@gmail.com>
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Zaiwen Wen, Xuanzhi Ren, Shangtong Zhang, LeanRLTheory,
  Terence Tao, sendov
-/

module

public import Mathlib.Analysis.InnerProductSpace.NormPow
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Basic.Real.ConjExponents

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Basic.Real.Sign
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Real powers, roots, and the absolute cube

Real powers are jointly continuous in the positive base and real exponent.
Every nonnegative real has a unique nonnegative root of each positive natural
degree, and the root function has an explicit derivative at positive arguments.
Natural absolute powers of degree at least two have an explicit second derivative.
The absolute cube has derivatives `3 * x * |x|` and `6 * |x|`, and the
second derivative fails to be differentiable at zero.

Further lemmas give limits of powers and roots, identities for powers of cubes,
a logarithmic criterion for bounding a geometric term, and a bound on a
truncated square by a higher absolute power. Bernoulli's inequality also gives
a tangent bound for the real power of a sum.

## References

* Terence Tao, *Analysis II*, Sections 4.2 and 4.5.
* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Sections 2.6 and 4.4.
* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapters 1 and 7.
* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 15.
-/

public section

open scoped Topology

open Filter

/-- For `0 ≤ P`, `0 < P + Q`, and `1 ≤ p`, the tangent bound at `P + Q` gives
`(P + Q)^p ≤ P^p + p * Q * (P + Q)^(p - 1)`. Dividing by the positive
power `(P + Q)^p` reduces the estimate to Bernoulli's inequality. -/
lemma Real.rpow_add_le_of_one_le {P Q p : ℝ} (hP : 0 ≤ P) (hPQ : 0 < P + Q) (hp : 1 ≤ p) :
    (P + Q) ^ p ≤ P ^ p + p * Q * (P + Q) ^ (p - 1) := by
  have hθ : 0 ≤ P / (P + Q) := div_nonneg hP hPQ.le
  have hb := one_add_mul_self_le_rpow_one_add (s := P / (P + Q) - 1) (by linarith) hp
  rw [show (1 : ℝ) + (P / (P + Q) - 1) = P / (P + Q) by ring] at hb
  have hpow : 0 < (P + Q) ^ p := Real.rpow_pos_of_pos hPQ p
  have hfrac : (P / (P + Q)) ^ p * (P + Q) ^ p = P ^ p := by
    rw [← Real.mul_rpow hθ hPQ.le, div_mul_cancel₀ _ hPQ.ne']
  have hsub : (P + Q) ^ (p - 1) = (P + Q) ^ p / (P + Q) := by
    rw [Real.rpow_sub hPQ, Real.rpow_one]
  have hbound : (P + Q) ^ p - p * Q * ((P + Q) ^ p / (P + Q)) ≤ P ^ p := by
    calc
      (P + Q) ^ p - p * Q * ((P + Q) ^ p / (P + Q)) =
          (1 + p * (P / (P + Q) - 1)) * (P + Q) ^ p := by
        field_simp [hPQ.ne']
        ring
      _ ≤ (P / (P + Q)) ^ p * (P + Q) ^ p := mul_le_mul_of_nonneg_right hb hpow.le
      _ = P ^ p := hfrac
  rw [hsub]
  linarith

/-- For a positive real base `x`, a real exponent `s`, and a natural exponent `m`,
the real power `x ^ (s + (m : ℝ))` splits as `x ^ s * x ^ m`. -/
lemma Real.rpow_add_natCast_of_pos {x : ℝ} (hx : 0 < x) (s : ℝ) (m : ℕ) :
    x ^ (s + (m : ℝ)) = x ^ s * x ^ m := by
  rw [Real.rpow_add hx, Real.rpow_natCast]

/-- For `0 < p < 2`, the quotient `δ / √(δ ^ p)` tends to zero as `δ` tends
to zero from above. -/
theorem Real.tendsto_div_sqrt_rpow_nhdsGT_zero
    {p : ℝ} (_hp_pos : 0 < p) (hp_lt : p < 2) :
    Tendsto
      (fun δ : ℝ ↦ δ / Real.sqrt (Real.rpow δ p))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (𝓝 0) := by
  have hExpPos : 0 < 1 - p / 2 := by
    exact sub_pos.mpr ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).2 (by simpa using hp_lt))
  have hId : Tendsto (fun δ : ℝ ↦ δ) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (𝓝 (0 : ℝ)) := by
    exact tendsto_id.mono_left nhdsWithin_le_nhds
  have hRpow :
      Tendsto
        (fun δ : ℝ ↦ δ ^ (1 - p / 2))
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (𝓝 (0 : ℝ)) :=
    Filter.Tendsto.rpow_const_nhds_zero hId hExpPos
  have hEq :
      (fun δ : ℝ ↦ δ ^ (1 - p / 2)) =ᶠ[nhdsWithin (0 : ℝ) (Set.Ioi 0)]
        fun δ : ℝ ↦ δ / Real.sqrt (Real.rpow δ p) := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    calc
      δ ^ (1 - p / 2) = δ ^ ((1 : ℝ) - p / 2) := by
            rfl
      _ = δ ^ (1 : ℝ) / δ ^ (p / 2) := by
            rw [Real.rpow_sub (show 0 < δ from hδ) (1 : ℝ) (p / 2)]
      _ = δ / δ ^ (p / 2) := by
            rw [Real.rpow_one]
      _ = δ / Real.sqrt (Real.rpow δ p) := by
            have hmul : (δ ^ p) ^ (1 / 2 : ℝ) = δ ^ (p / 2) := by
              calc
                (δ ^ p) ^ (1 / 2 : ℝ) = δ ^ (p * (1 / 2 : ℝ)) := by
                      symm
                      exact Real.rpow_mul (le_of_lt (show 0 < δ from hδ)) p (1 / 2 : ℝ)
                _ = δ ^ (p / 2) := by
                      congr 1
                      ring
            rw [Real.sqrt_eq_rpow]
            change δ / δ ^ (p / 2) = δ / ((δ ^ p) ^ (1 / 2 : ℝ))
            rw [hmul]
  -- Rewrite the scalar factor to a single positive real power on `0+`.
  exact hRpow.congr' hEq

/-- The real-power map on the product of positive real bases and real exponents is continuous. -/
public theorem Real.continuous_rpow_Ioi_prod :
    Continuous (fun p : Set.Ioi (0 : ℝ) × ℝ => ((p.1 : ℝ) ^ p.2)) := by
  have hBase :
      Continuous (fun p : Set.Ioi (0 : ℝ) × ℝ => ((p.1 : Set.Ioi (0 : ℝ)) : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hExp : Continuous (fun p : Set.Ioi (0 : ℝ) × ℝ => p.2) :=
    continuous_snd
  have hSide : ∀ p : Set.Ioi (0 : ℝ) × ℝ, ((p.1 : ℝ) ≠ 0 ∨ 0 < p.2) :=
    fun p => Or.inl (ne_of_gt p.1.property)
  simpa using hBase.rpow hExp hSide

/-- A logarithmic lower bound on the natural index makes the scaled geometric term with
base `1 / 2` at most a given positive tolerance. -/
public theorem Real.geometric_term_le_epsilon_of_log_bound
    {a0 ε : ℝ} (ha0 : 0 < a0) (hε : 0 < ε) {m : ℕ}
    (hlog :
      (2 / Real.log 2) * (Real.log a0 + Real.log (1 / ε)) ≤ (m : ℝ)) :
    ((1 / 2 : ℝ) ^ ((m : ℝ) / 2)) * a0 ≤ ε := by
  -- Convert the threshold into a bound on the logarithm of `a0 * (1 / ε)`.
  have hlog2_pos : 0 < Real.log 2 := by
    exact Real.log_pos (by norm_num)
  have hscaled :
      Real.log a0 + Real.log (1 / ε) ≤ ((m : ℝ) / 2) * Real.log 2 := by
    have hquot :
        (2 * (Real.log a0 + Real.log (1 / ε))) / Real.log 2 ≤ (m : ℝ) := by
      have hrewrite :
          (2 / Real.log 2) * (Real.log a0 + Real.log (1 / ε)) =
            (2 * (Real.log a0 + Real.log (1 / ε))) / Real.log 2 := by
        ring
      rw [hrewrite] at hlog
      exact hlog
    have hmul :
        2 * (Real.log a0 + Real.log (1 / ε)) ≤ (m : ℝ) * Real.log 2 := by
      exact (div_le_iff₀ hlog2_pos).mp hquot
    calc
      Real.log a0 + Real.log (1 / ε) =
          (2 * (Real.log a0 + Real.log (1 / ε))) / 2 := by
        ring
      _ ≤ ((m : ℝ) * Real.log 2) / 2 := by
        exact div_le_div_of_nonneg_right hmul (by norm_num)
      _ = ((m : ℝ) / 2) * Real.log 2 := by
        ring
  -- Compare the logarithms of the concrete quantities appearing in the target inequality.
  have hlog_compare :
      Real.log (a0 * (1 / ε)) ≤ Real.log ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
    rw [show Real.log (a0 * (1 / ε)) = Real.log (a0 * (ε⁻¹)) by simp [one_div]]
    rw [Real.log_mul ha0.ne' (inv_ne_zero hε.ne')]
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    simpa [one_div] using hscaled
  have hmul_le :
      a0 * (1 / ε) ≤ (2 : ℝ) ^ ((m : ℝ) / 2) := by
    exact (Real.log_le_log_iff (mul_pos ha0 (one_div_pos.mpr hε))
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)).mp hlog_compare
  -- Rewrite the target as a division by `2 ^ (m / 2)` and divide the previous inequality.
  have hpow_pos : 0 < (2 : ℝ) ^ ((m : ℝ) / 2) :=
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _
  have hbound :
      a0 / ((2 : ℝ) ^ ((m : ℝ) / 2)) ≤ ε := by
    have hmul_eps : a0 ≤ ε * ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
      calc
        a0 = (a0 * (1 / ε)) * ε := by
          field_simp [hε.ne']
        _ ≤ ((2 : ℝ) ^ ((m : ℝ) / 2)) * ε := by
          gcongr
        _ = ε * ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
          ring
    exact (div_le_iff₀ hpow_pos).mpr (by simpa [mul_comm, mul_left_comm, mul_assoc] using hmul_eps)
  have hhalf :
      (1 / 2 : ℝ) ^ ((m : ℝ) / 2) = ((2 : ℝ) ^ ((m : ℝ) / 2))⁻¹ := by
    rw [show (1 / 2 : ℝ) = ((2 : ℝ)⁻¹) by norm_num, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    ((1 / 2 : ℝ) ^ ((m : ℝ) / 2)) * a0 = a0 / ((2 : ℝ) ^ ((m : ℝ) / 2)) := by
      rw [hhalf]
      ring
    _ ≤ ε := hbound

/-- Every positive real number has a positive root of each positive natural degree. -/
public theorem Real.exists_pos_pow_eq {k : ℕ} (hk : 0 < k) {y : ℝ} (hy : 0 < y) :
    ∃ x : ℝ, 0 < x ∧ x ^ k = y := by
  exact ⟨y ^ ((k : ℝ)⁻¹), Real.rpow_pos_of_pos hy _,
    Real.rpow_inv_natCast_pow hy.le (Nat.ne_of_gt hk)⟩

open scoped BigOperators Topology

namespace Real

/-- For a nonnegative real `c`, the roots `(c^n)^(1 / (n + 1))`, viewed in
`ℝ≥0∞`, tend to `c`. -/
lemma root_const_pow_tendsto_const {c : ℝ} (hc : 0 ≤ c) :
    Filter.Tendsto
      (fun n : ℕ =>
        ENNReal.ofReal (Real.rpow (c ^ n) (1 / (n + 1 : ℝ)))) Filter.atTop
      (𝓝 (ENNReal.ofReal c)) := by
  refine ENNReal.tendsto_ofReal ?_
  have hpow :
      Filter.Tendsto (fun n : ℕ => Real.rpow c ((n : ℝ) / (n + 1))) Filter.atTop
        (𝓝 (Real.rpow c 1)) := by
    refine Filter.Tendsto.rpow ?_ (tendsto_natCast_div_add_atTop (1 : ℝ)) ?_
    · exact tendsto_const_nhds
    · exact Or.inr (by norm_num)
  have hpow' :
      Filter.Tendsto (fun n : ℕ => Real.rpow (c ^ n) (1 / (n + 1 : ℝ))) Filter.atTop
        (𝓝 (Real.rpow c 1)) := by
    refine hpow.congr' ?_
    exact Filter.Eventually.of_forall (fun n => by
      simpa [Real.rpow_eq_pow, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
        (Real.rpow_natCast_mul hc n (1 / (n + 1 : ℝ))))
  simpa [Real.rpow_one] using hpow'

/-- For natural numbers `N` and `m`, the real power of the natural
cube `N ^ 3` with exponent `-m / 3` equals the integer power `N ^ (-m)`,
including when `N = 0`. -/
theorem cubic_rpow_neg_nat (N m : ℕ) :
    ((N ^ 3 : ℕ) : ℝ) ^ (-(m : ℝ) / 3) = (N : ℝ) ^ (-(m : ℤ)) := by
  rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
  simp only [Nat.cast_ofNat]
  have hexponent : (3 : ℝ) * (-(m : ℝ) / 3) = -(m : ℝ) := by
    ring
  rw [hexponent, Real.rpow_neg_natCast]

/-- The real power of a natural cube with exponent `-1 / 3`
equals the reciprocal of its natural base, including when that base is zero. -/
theorem cubic_rpow_neg_third (N : ℕ) :
    ((N ^ 3 : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) = (N : ℝ)⁻¹ := by
  simpa only [Nat.cast_one, Int.natCast_one, zpow_neg_one] using cubic_rpow_neg_nat N 1

/-- Raising the square of a positive real number to the power `3 / 2` gives its cube. -/
theorem rpow_sq_three_halves_of_pos {x : ℝ} (hx : 0 < x) :
    Real.rpow (x ^ 2) (3 / 2 : ℝ) = x ^ 3 := by
  calc
    Real.rpow (x ^ 2) (3 / 2 : ℝ) = Real.rpow x ((2 : ℝ) * (3 / 2 : ℝ)) :=
      (Real.rpow_natCast_mul hx.le 2 (3 / 2 : ℝ)).symm
    _ = x ^ 3 := by
      rw [show (2 : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) by norm_num]
      exact Real.rpow_natCast x 3

end Real

namespace Real

open Asymptotics

/-- Away from zero, the absolute value agrees locally with a signed linear map. -/
public lemma abs_eq_sign_mul_nhds
  {x : ℝ} (hx : x ≠ 0) :
  (fun y => |y|) =ᶠ[𝓝 x] fun y => x.sign * y := by
  have hfx : 0 < |x| := by simp [abs_pos.mpr hx]
  apply Metric.eventually_nhds_iff.mpr
  use |x| / 2
  constructor
  linarith
  intro y hy
  simp
  simp [dist] at hy
  by_cases hx0 : 0 < x
  case pos =>
    simp [Real.sign_of_pos hx0]
    simp [abs_of_pos hx0] at hy
    rw [←abs_neg, neg_sub] at hy
    have : x - y ≤ |x - y| := by
      apply le_abs_self
    linarith
  case neg =>
    simp at hx0
    have : x < 0 := by apply lt_of_le_of_ne hx0 hx
    simp [Real.sign_of_neg this]
    simp [abs_of_neg this] at hy
    have := le_abs_self (y - x)
    linarith

/-- For a natural degree `n ≥ 2`, the first derivative of the absolute power,
`x ↦ n * |x| ^ (n - 2) * x`, has derivative `n * (n - 1) * |x| ^ (n - 2)`
at every real `x`. -/
theorem hasDerivAt_abs_pow_derivative {x : ℝ} {n : ℕ} (hn : 2 ≤ n) :
  HasDerivAt (fun x : ℝ => n * |x| ^ (n - 2) * x)
    (n * (n - 1) * |x| ^ (n - 2)) x := by
  by_cases hx : x ≠ 0
  case pos =>
    have this : (fun y : ℝ => n * |y| ^ (n - 2) * y) =ᶠ[𝓝 x]
        (fun y : ℝ => n * (x.sign * y) ^ (n - 2) * y) := by
      filter_upwards [abs_eq_sign_mul_nhds hx] with y hy
      change |y| = x.sign * y at hy
      rw [hy]
    apply HasDerivAt.congr_of_eventuallyEq (h₁ := this)
    have hfun : (fun y : ℝ => n * (x.sign * y) ^ (n - 2) * y) =
        (fun y : ℝ => n * (x.sign ^ (n - 2) * y ^ (n - 1))) := by
      funext y
      rw [mul_pow, mul_assoc, mul_assoc, ← pow_succ, show n - 2 + 1 = n - 1 by omega]
    rw [hfun]
    have := (((hasDerivAt_id' x).pow (n - 1)).const_mul
      (x.sign ^ (n - 2))).const_mul (n : ℝ)
    simp at this
    apply HasDerivAt.congr_deriv this
    by_cases hx0 : 0 < x
    case pos =>
      simp [Real.sign_of_pos hx0, abs_of_pos hx0]
      rw [mul_assoc]
      have : n - 1 - 1 = n - 2 := by omega
      rw [this]
      simp
      apply Or.inl
      apply Or.inl
      have : 1 ≤ n := by linarith
      simp [this]
    case neg =>
      simp at hx0
      have : x < 0 := by apply lt_of_le_of_ne hx0 hx
      simp [Real.sign_of_neg this, abs_of_neg this]
      conv_rhs =>
        rw [mul_assoc, neg_pow]
      have : n - 1 - 1 = n - 2 := by omega
      rw [this]
      simp
      apply Or.inl
      rw [←mul_assoc, mul_comm (a := (-1) ^ (n - 2)), mul_assoc]
      simp
      apply Or.inl
      have : 1 ≤ n := by linarith
      simp [this]
  case neg =>
    by_cases hn₁ : n = 2
    case pos =>
      simp [hn₁]
      have := (hasDerivAt_id' x).const_mul 2
      apply HasDerivAt.congr_deriv this
      linarith
    have hn₂ : 2 < n := by
      apply lt_of_le_of_ne hn
      by_contra h
      exact hn₁ h.symm
    simp at hx
    simp [hx]
    apply hasDerivAt_iff_isLittleO.mpr
    simp
    apply isLittleO_iff.mpr
    simp
    intro c hc
    apply Metric.eventually_nhds_iff.mpr
    rw [zero_pow (by omega)]
    simp
    refine ⟨?ε, ?hεpos, ?hε⟩
    case ε => exact (c / n) ^ (1 / ((n : ℝ) - 2))
    case hεpos => positivity
    case hε =>
      intro y hy
      apply mul_le_mul_of_nonneg_right
      grw [hy]
      rw [←Real.rpow_mul_natCast, Nat.cast_sub]
      simp
      rw [inv_mul_cancel₀]
      simp
      rw [←mul_div_assoc, mul_div_cancel_left₀]
      simp
      linarith
      apply ne_of_gt
      simp
      exact hn₂
      linarith
      apply div_nonneg
      linarith
      simp
      apply abs_nonneg

end Real

@[expose] public section

/-- The function `x ↦ |x|^3` on `ℝ`. -/
def Real.absCube : ℝ → ℝ :=
  fun x => |x| ^ (3 : ℕ)

/-- The natural absolute cube agrees with the real power of exponent three. -/
private lemma Real.absCube_eq_absRpowThree :
    Real.absCube = fun x : ℝ => |x| ^ (3 : ℝ) := by
  funext x
  simp [Real.absCube]

/-- The derivative of the absolute cube at `x` is `3 * x * |x|`. -/
lemma Real.hasDerivAt_absCube (x : ℝ) :
    HasDerivAt Real.absCube (3 * x * |x|) x := by
  have hRpow := hasDerivAt_abs_rpow x (by norm_num : (1 : ℝ) < 3)
  have hDerivEq : 3 * |x| ^ ((3 : ℝ) - 2) * x = 3 * x * |x| := by
    calc
      3 * |x| ^ ((3 : ℝ) - 2) * x = 3 * |x| ^ (1 : ℝ) * x := by norm_num
      _ = 3 * |x| * x := by simp [Real.rpow_one]
      _ = 3 * x * |x| := by ring
  have hMain : HasDerivAt (fun y : ℝ => |y| ^ (3 : ℝ)) (3 * x * |x|) x :=
    hRpow.congr_deriv hDerivEq
  simpa [Real.absCube_eq_absRpowThree] using hMain

/-- The function `x ↦ x * |x|` has derivative `2 * |x|` at every real point. -/
lemma Real.hasDerivAt_mul_abs (x : ℝ) :
    HasDerivAt (fun y : ℝ => y * |y|) (2 * |x|) x := by
  by_cases hx0 : x = 0
  · subst hx0
    have hZero : HasDerivAt (fun y : ℝ => y * |y|) 0 0 := by
      refine (hasDerivAt_iff_tendsto_slope_zero).2 ?_
      have hAbs : Filter.Tendsto (fun t : ℝ => |t|) (nhdsWithin (0 : ℝ) ({0}ᶜ)) (nhds (0 : ℝ)) := by
        have hcont : Continuous (fun t : ℝ => |t|) := continuous_abs
        simpa using hcont.continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) ({0}ᶜ) ≤ nhds (0 : ℝ))
      have hEq :
          (fun t : ℝ => t⁻¹ • ((0 + t) * |0 + t| - 0 * |0|)) =ᶠ[nhdsWithin (0 : ℝ) ({0}ᶜ)]
            (fun t : ℝ => |t|) := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        have ht0 : t ≠ 0 := by simpa using ht
        calc
          t⁻¹ • ((0 + t) * |0 + t| - 0 * |0|) = t⁻¹ * (t * |t|) := by simp [smul_eq_mul]
          _ = (t⁻¹ * t) * |t| := by ring
          _ = |t| := by simp [ht0]
      have hSlope :
          Filter.Tendsto (fun t : ℝ => t⁻¹ • ((0 + t) * |0 + t| - 0 * |0|))
            (nhdsWithin (0 : ℝ) ({0}ᶜ)) (nhds (0 : ℝ)) :=
        Filter.Tendsto.congr' hEq.symm hAbs
      exact hSlope
    exact hZero.congr_deriv (by simp)
  · by_cases hxpos : 0 < x
    · have hMul : HasDerivAt (fun y : ℝ => y * |y|) (1 * |x| + x * 1) x := by
        exact (hasDerivAt_id x).mul (hasDerivAt_abs_pos hxpos)
      have hDerivEq : 1 * |x| + x * 1 = 2 * |x| := by
        rw [abs_of_pos hxpos]
        ring
      exact hMul.congr_deriv hDerivEq
    · have hxneg : x < 0 := lt_of_le_of_ne (le_of_not_gt hxpos) hx0
      have hMul : HasDerivAt (fun y : ℝ => y * |y|) (1 * |x| + x * (-1)) x := by
        exact (hasDerivAt_id x).mul (hasDerivAt_abs_neg hxneg)
      have hDerivEq : 1 * |x| + x * (-1) = 2 * |x| := by
        rw [abs_of_neg hxneg]
        ring
      exact hMul.congr_deriv hDerivEq

/-- The derivative of the first derivative of the absolute cube at `x` is `6 * |x|`. -/
lemma Real.hasDerivAt_deriv_absCube (x : ℝ) :
    HasDerivAt (deriv Real.absCube) (6 * |x|) x := by
  have hDerivAbsCube : deriv Real.absCube = fun y : ℝ => 3 * y * |y| := by
    funext y
    exact (Real.hasDerivAt_absCube y).deriv
  have hCore : HasDerivAt (fun y : ℝ => 3 * y * |y|) (3 * (2 * |x|)) x := by
    simpa [mul_assoc] using (Real.hasDerivAt_mul_abs x).const_mul 3
  have hMain : HasDerivAt (deriv Real.absCube) (3 * (2 * |x|)) x := by
    simpa [hDerivAbsCube] using hCore
  exact hMain.congr_deriv (by ring)

/-- The function `x ↦ 6 * |x|` is not differentiable at zero. -/
private lemma Real.not_differentiableAt_six_mul_abs_zero :
    ¬DifferentiableAt ℝ (fun x : ℝ => 6 * |x|) 0 := by
  intro h
  have hAbs : DifferentiableAt ℝ (fun x : ℝ => |x|) 0 := by
    simpa [mul_assoc] using h.const_mul (1 / (6 : ℝ))
  exact not_differentiableAt_abs_zero hAbs

/-- The absolute cube and its first derivative are differentiable everywhere, with derivatives `3 * x * |x|` and `6 * |x|`, while its second derivative is not differentiable at zero. -/
theorem Real.absCube_twiceDifferentiable_and_not_threeTimesDifferentiableAt_zero :
    Differentiable ℝ Real.absCube ∧
      Differentiable ℝ (deriv Real.absCube) ∧
        (∀ x : ℝ, deriv Real.absCube x = 3 * x * |x|) ∧
          (∀ x : ℝ, deriv (deriv Real.absCube) x = 6 * |x|) ∧
            ¬DifferentiableAt ℝ (deriv (deriv Real.absCube)) 0 := by
  have hDiffAbsCube : Differentiable ℝ Real.absCube := by
    intro x
    exact (Real.hasDerivAt_absCube x).differentiableAt
  have hDerivFormula : ∀ x : ℝ, deriv Real.absCube x = 3 * x * |x| := by
    intro x
    exact (Real.hasDerivAt_absCube x).deriv
  have hHasDerivDerivAbsCube : ∀ x : ℝ, HasDerivAt (deriv Real.absCube) (6 * |x|) x := by
    intro x
    exact Real.hasDerivAt_deriv_absCube x
  have hDiffDerivAbsCube : Differentiable ℝ (deriv Real.absCube) := by
    intro x
    exact (hHasDerivDerivAbsCube x).differentiableAt
  have hSecondDerivFormula : ∀ x : ℝ, deriv (deriv Real.absCube) x = 6 * |x| := by
    intro x
    exact (hHasDerivDerivAbsCube x).deriv
  have hNotDiffAtZero : ¬DifferentiableAt ℝ (deriv (deriv Real.absCube)) 0 := by
    intro h
    have hEq : deriv (deriv Real.absCube) = fun x : ℝ => 6 * |x| := by
      funext x
      exact hSecondDerivFormula x
    have hContradiction : DifferentiableAt ℝ (fun x : ℝ => 6 * |x|) 0 := by
      simpa [hEq] using h
    exact Real.not_differentiableAt_six_mul_abs_zero hContradiction
  exact ⟨hDiffAbsCube, hDiffDerivAbsCube, hDerivFormula, hSecondDerivFormula, hNotDiffAtZero⟩


/-- A nonnegative real has a unique nonnegative nth root, with the explicit rpow derivative on positive reals. -/
theorem Real.nth_root_exists_unique_and_deriv (n : ℕ) (hn : 0 < n) (x : ℝ)
    (hx : 0 ≤ x) :
    (∃! y : ℝ, 0 ≤ y ∧ y ^ n = x) ∧
      ∃ g : ℝ → ℝ, g = (fun t => t ^ (1 / (n : ℝ))) ∧
        ContDiffOn ℝ 1 g (Set.Ioi 0) ∧
        ∀ t ∈ Set.Ioi (0 : ℝ),
          derivWithin g (Set.Ioi 0) t =
            (1 / (n : ℝ)) * t ^ (((1 : ℝ) - (n : ℝ)) / (n : ℝ)) := by
  classical
  have hn_ne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
  have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_ne
  set g : ℝ → ℝ := fun t : ℝ => t ^ (1 / (n : ℝ))
  have hxroot : 0 ≤ g x ∧ (g x) ^ n = x := by
    constructor
    · simpa [g] using Real.rpow_nonneg hx (1 / (n : ℝ))
    · simpa [g, one_div] using Real.rpow_inv_natCast_pow hx hn_ne
  have huniq : ∀ y : ℝ, 0 ≤ y ∧ y ^ n = x → y = g x := by
    intro y hy
    have hy_pow : (y ^ n : ℝ) ^ (1 / (n : ℝ)) = y := by
      simpa [one_div] using Real.pow_rpow_inv_natCast (x := y) hy.1 hn_ne
    have : g x = y := by simpa [g, hy.2, one_div] using hy_pow
    exact this.symm
  have hcontId : ContDiffOn ℝ 1 (fun t : ℝ => t) (Set.Ioi 0) :=
    (contDiff_id : ContDiff ℝ 1 fun t : ℝ => t).contDiffOn
  have hcont_g : ContDiffOn ℝ 1 g (Set.Ioi 0) := by
    have hnonzero : ∀ t ∈ Set.Ioi (0 : ℝ), (t : ℝ) ≠ 0 := fun t ht => ne_of_gt ht
    simpa [g] using hcontId.rpow_const_of_ne (p := 1 / (n : ℝ)) hnonzero
  have hcoef : (n : ℝ)⁻¹ - 1 = ((1 : ℝ) - (n : ℝ)) / (n : ℝ) := by
    have htemp :
        (1 / (n : ℝ)) - (n : ℝ) / (n : ℝ) = ((1 : ℝ) - (n : ℝ)) / (n : ℝ) := by
      simpa [sub_eq_add_neg] using (div_sub_div_same (1 : ℝ) (n : ℝ) (n : ℝ))
    have hdiv : (n : ℝ) / (n : ℝ) = 1 := by simp [hn_real]
    simpa [one_div, hdiv] using htemp
  have hderiv_formula :
      ∀ t ∈ Set.Ioi (0 : ℝ),
        derivWithin g (Set.Ioi 0) t =
          (1 / (n : ℝ)) * t ^ (((1 : ℝ) - (n : ℝ)) / (n : ℝ)) := by
    intro t ht
    have huniqDiff : UniqueDiffWithinAt ℝ (Set.Ioi 0) t :=
      IsOpen.uniqueDiffWithinAt isOpen_Ioi ht
    have hdiff : DifferentiableWithinAt ℝ (fun u : ℝ => u) (Set.Ioi 0) t := by
      exact differentiableWithinAt_id
    have hmain :=
      derivWithin_rpow_const (p := 1 / (n : ℝ)) (hf := hdiff)
        (hx := Or.inl (ne_of_gt ht)) (hxs := huniqDiff)
    have hId : derivWithin (fun u : ℝ => u) (Set.Ioi 0) t = (1 : ℝ) :=
      derivWithin_id' (𝕜 := ℝ) (s := Set.Ioi 0) (x := t) huniqDiff
    simpa [g, hcoef, hId, mul_comm, mul_left_comm, mul_assoc] using hmain
  refine ⟨?_, ?_⟩
  · refine ⟨g x, ?_, ?_⟩
    · exact hxroot
    · intro y hy
      exact huniq y hy
  · refine ⟨g, rfl, hcont_g, hderiv_formula⟩

/-- If `ε`, `δ`, and `v` are positive and `x²` exceeds `ε² v`, then `x²` is bounded by the
absolute power of order `2 + δ` scaled by `ε⁻ᵟ` and the inverse of `v ^ (δ / 2)`. -/
theorem Real.sq_le_mul_rpow_abs_of_lt_scaled_sq
    {x ε δ v : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hv : 0 < v)
    (hx : ε ^ 2 * v < x ^ 2) :
    x ^ 2 ≤ ε ^ (-δ) * (Real.rpow v (δ / 2))⁻¹ * Real.rpow |x| (2 + δ) := by
  -- Proof comment: raise the truncation inequality to the exponent `δ / 2`.
  have hpow : ε ^ δ * Real.rpow v (δ / 2) ≤ Real.rpow |x| δ := by
    have hpow' :=
      Real.rpow_le_rpow (by positivity : 0 ≤ ε ^ 2 * v) hx.le (by positivity : 0 ≤ δ / 2)
    have hεrewrite : (ε ^ 2 : ℝ) ^ (δ / 2) = ε ^ δ := by
      calc
        (ε ^ 2 : ℝ) ^ (δ / 2) = ε ^ ((2 : ℝ) * (δ / 2)) := by
          simpa using (Real.rpow_natCast_mul hε.le 2 (δ / 2)).symm
        _ = ε ^ δ := by
          congr 1
          ring
    have hxrewrite : (x ^ 2 : ℝ) ^ (δ / 2) = Real.rpow |x| δ := by
      calc
        (x ^ 2 : ℝ) ^ (δ / 2) = (|x| ^ 2 : ℝ) ^ (δ / 2) := by rw [sq_abs]
        _ = |x| ^ ((2 : ℝ) * (δ / 2)) := by
          simpa using (Real.rpow_natCast_mul (abs_nonneg x) 2 (δ / 2)).symm
        _ = Real.rpow |x| δ := by
          congr 1
          ring
    calc
      ε ^ δ * Real.rpow v (δ / 2) = ε ^ δ * (v ^ (δ / 2) : ℝ) := by
        rfl
      _ = (ε ^ 2 * v) ^ (δ / 2) := by
        rw [Real.mul_rpow (by positivity) hv.le, hεrewrite]
      _ ≤ (x ^ 2) ^ (δ / 2) := hpow'
      _ = Real.rpow |x| δ := hxrewrite
  -- Proof comment: multiply by `|x| ^ 2` and fold the powers into `|x| ^ (2 + δ)`.
  have hmul : |x| ^ 2 * (ε ^ δ * Real.rpow v (δ / 2)) ≤ Real.rpow |x| (2 + δ) := by
    have habs_add : |x| ^ 2 * Real.rpow |x| δ = Real.rpow |x| (2 + δ) := by
      symm
      change |x| ^ ((2 : ℝ) + δ) = |x| ^ (2 : ℕ) * |x| ^ δ
      rw [Real.rpow_add_of_nonneg (abs_nonneg x) (by positivity : 0 ≤ (2 : ℝ)) hδ.le,
        Real.rpow_two]
    calc
      |x| ^ 2 * (ε ^ δ * Real.rpow v (δ / 2)) ≤ |x| ^ 2 * Real.rpow |x| δ := by
        gcongr
      _ = Real.rpow |x| (2 + δ) := habs_add
  have hconst_pos : 0 < ε ^ δ * Real.rpow v (δ / 2) := by
    exact mul_pos (Real.rpow_pos_of_pos hε _) (Real.rpow_pos_of_pos hv _)
  have hmain : |x| ^ 2 ≤ (ε ^ δ * Real.rpow v (δ / 2))⁻¹ * Real.rpow |x| (2 + δ) := by
    rw [le_inv_mul_iff₀ hconst_pos]
    simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
  -- Proof comment: rewrite the reciprocal constant as `ε ^ (-δ) * v ^ (-δ / 2)`.
  calc
    x ^ 2 = |x| ^ 2 := by rw [sq_abs]
    _ ≤ (ε ^ δ * Real.rpow v (δ / 2))⁻¹ * Real.rpow |x| (2 + δ) := hmain
    _ = ε ^ (-δ) * (Real.rpow v (δ / 2))⁻¹ * Real.rpow |x| (2 + δ) := by
      rw [mul_inv_rev, Real.rpow_neg hε.le]
      ac_rfl

namespace Real

/-- The signed power used in Hölder duality tests is the real power `‖t‖ ^ (q - 1)`,
negated when `t < 0`. -/
noncomputable def dualPower (q t : ℝ) : ℝ :=
  if t < 0 then -(‖t‖ ^ (q - 1)) else ‖t‖ ^ (q - 1)

/-- The norm of a signed power is the `(q - 1)`st power of the norm. -/
lemma norm_dualPower (q t : ℝ) : ‖dualPower q t‖ = ‖t‖ ^ (q - 1) := by
  unfold dualPower
  split <;> simp only [norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg t) _)]

/-- For `1 < q`, multiplying the signed power of `t` by `t` gives `‖t‖ ^ q`. -/
lemma dualPower_mul {q : ℝ} (hq : 1 < q) (t : ℝ) :
    dualPower q t * t = ‖t‖ ^ q := by
  have h : dualPower q t * t = ‖t‖ ^ (q - 1) * ‖t‖ := by
    by_cases ht : t < 0
    · simp only [dualPower, ite_eq_left ht, Real.norm_of_nonpos ht.le]
      ring
    · simp only [dualPower, ite_eq_right ht, Real.norm_of_nonneg (le_of_not_gt ht)]
  rw [h]
  by_cases ht : t = 0
  · subst t
    simp [Real.zero_rpow (by linarith : q ≠ 0)]
  · have htpos : 0 < ‖t‖ := norm_pos_iff.mpr ht
    calc
      _ = ‖t‖ ^ (q - 1) * ‖t‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = ‖t‖ ^ ((q - 1) + 1) := (Real.rpow_add htpos _ _).symm
      _ = _ := by rw [sub_add_cancel]

/-- For Hölder-conjugate exponents `p` and `q`, if nonnegative `I` and `C` satisfy
`I ≤ C * I ^ p⁻¹`, then `I ≤ C ^ q`. -/
lemma rpow_bound_of_le_mul_rpow {I C p q : ℝ} (hI : 0 ≤ I) (hC : 0 ≤ C)
    (hpq : p.HolderConjugate q) (h : I ≤ C * I ^ p⁻¹) : I ≤ C ^ q := by
  rcases eq_or_lt_of_le hI with hzero | hpos
  · rw [← hzero]
    exact Real.rpow_nonneg hC _
  have hsplit : I ^ p⁻¹ * I ^ q⁻¹ = I := by
    rw [← Real.rpow_add hpos, hpq.inv_add_inv_eq_one, Real.rpow_one]
  have hroot : I ^ q⁻¹ ≤ C := by
    nlinarith [Real.rpow_pos_of_pos hpos p⁻¹]
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hI _) hroot hpq.symm.pos.le
  rwa [← Real.rpow_mul hI, inv_mul_cancel₀ hpq.symm.ne_zero, Real.rpow_one] at hp

/-- For positive scale `A` and base `δ`, multiplying the real power
`-r` of `A * δ ^ k` by `C * δ` gives the noise exponent `1 - k * r` and factor
`C * A ^ (-r)`. -/
lemma mul_mul_scaled_rpow {C A δ k r : ℝ} (hA : 0 < A) (hδ : 0 < δ) :
    C * δ * (A * δ ^ k) ^ (-r) = C * A ^ (-r) * δ ^ (1 - k * r) := by
  rw [Real.mul_rpow hA.le (Real.rpow_nonneg hδ.le k), ← Real.rpow_mul hδ.le]
  have hpw : δ * δ ^ (k * -r) = δ ^ (1 - k * r) := by
    calc
      _ = δ ^ (1 : ℝ) * δ ^ (k * -r) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hδ]; congr 1; ring
  calc
    _ = C * A ^ (-r) * (δ * δ ^ (k * -r)) := by ring
    _ = _ := by rw [hpw]

/-- A balanced weighted sum of opposite powers on positive inputs is bounded
below by its value at unit scale. -/
lemma weightedPowerProfile_ge
    {A B a b t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (_ha : 0 < a) (_hb : 0 < b)
    (h_balance : A * a = B * b) (ht : 0 < t) :
    A + B ≤ A * t ^ a + B * t ^ (-b) := by
  have hAB_pos : 0 < A + B := add_pos hA hB
  have hAB_ne : A + B ≠ 0 := ne_of_gt hAB_pos
  have hw :
      A / (A + B) + B / (A + B) = 1 := by
    field_simp [hAB_ne]
  have hgeom_one :
      (t ^ a) ^ (A / (A + B)) * (t ^ (-b)) ^ (B / (A + B)) = 1 := by
    rw [← Real.rpow_mul ht.le a (A / (A + B))]
    rw [← Real.rpow_mul ht.le (-b) (B / (A + B))]
    rw [← Real.rpow_add ht]
    have hexp :
        a * (A / (A + B)) + (-b) * (B / (A + B)) = 0 := by
      field_simp [hAB_ne]
      linarith
    rw [hexp, Real.rpow_zero]
  have hweighted :
      1 ≤
        (A / (A + B)) * t ^ a + (B / (A + B)) * t ^ (-b) := by
    have hgm :
        (t ^ a) ^ (A / (A + B)) * (t ^ (-b)) ^ (B / (A + B)) ≤
          (A / (A + B)) * t ^ a + (B / (A + B)) * t ^ (-b) :=
      Real.geom_mean_le_arith_mean2_weighted
        (show 0 ≤ A / (A + B) by positivity)
        (show 0 ≤ B / (A + B) by positivity)
        (show 0 ≤ t ^ a by positivity)
        (show 0 ≤ t ^ (-b) by positivity)
        hw
    calc
      1 = (t ^ a) ^ (A / (A + B)) * (t ^ (-b)) ^ (B / (A + B)) := by
            exact hgeom_one.symm
      _ ≤
          (A / (A + B)) * t ^ a + (B / (A + B)) * t ^ (-b) := hgm
  -- Multiply the weighted-AM-GM lower bound by the common positive denominator.
  calc
    A + B = (A + B) * 1 := by ring
    _ ≤
        (A + B) *
          ((A / (A + B)) * t ^ a + (B / (A + B)) * t ^ (-b)) :=
      mul_le_mul_of_nonneg_left hweighted hAB_pos.le
    _ = A * t ^ a + B * t ^ (-b) := by
      field_simp [hAB_ne]

/-- A balanced weighted sum of opposite powers with positive weights and
exponents attains its unit-scale value exactly at unit scale. -/
lemma weightedPowerProfile_eq_iff
    {A B a b t : ℝ}
    (hA : 0 < A) (hB : 0 < B) (ha : 0 < a) (hb : 0 < b)
    (h_balance : A * a = B * b) (ht : 0 < t) :
    A * t ^ a + B * t ^ (-b) = A + B ↔ t = 1 := by
  have hAB_pos : 0 < A + B := add_pos hA hB
  have hAB_ne : A + B ≠ 0 := ne_of_gt hAB_pos
  have hw1 : 0 < A / (A + B) := div_pos hA hAB_pos
  have hw2 : 0 < B / (A + B) := div_pos hB hAB_pos
  have hw :
      A / (A + B) + B / (A + B) = 1 := by
    field_simp [hAB_ne]
  have hgeom_one :
      (t ^ a) ^ (A / (A + B)) * (t ^ (-b)) ^ (B / (A + B)) = 1 := by
    rw [← Real.rpow_mul ht.le a (A / (A + B))]
    rw [← Real.rpow_mul ht.le (-b) (B / (A + B))]
    rw [← Real.rpow_add ht]
    have hexp :
        a * (A / (A + B)) + (-b) * (B / (A + B)) = 0 := by
      field_simp [hAB_ne]
      linarith
    rw [hexp, Real.rpow_zero]
  have hab_ne : a + b ≠ 0 := by
    linarith
  constructor
  · intro h_eq
    -- Convert equality of the source profile to equality in weighted AM-GM.
    have hweighted_eq :
        (A / (A + B)) * t ^ a + (B / (A + B)) * t ^ (-b) = 1 := by
      calc
        (A / (A + B)) * t ^ a + (B / (A + B)) * t ^ (-b)
            = (A * t ^ a + B * t ^ (-b)) / (A + B) := by
                field_simp [hAB_ne]
        _ = (A + B) / (A + B) := by rw [h_eq]
        _ = 1 := by field_simp [hAB_ne]
    have hpow_eq :
        t ^ a = t ^ (-b) := by
      refine
        (Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos
          hw1 hw2 (by positivity) (by positivity) hw).mp ?_
      rw [hgeom_one, hweighted_eq]
    have hpow_one :
        t ^ (a + b) = 1 := by
      calc
        t ^ (a + b) = t ^ a * t ^ b := by
          rw [← Real.rpow_add ht]
        _ = t ^ (-b) * t ^ b := by rw [hpow_eq]
        _ = t ^ (-b + b) := by rw [← Real.rpow_add ht]
        _ = 1 := by rw [neg_add_cancel, Real.rpow_zero]
    exact
      (Real.rpow_left_inj ht.le (show 0 ≤ (1 : ℝ) by positivity) hab_ne).mp
        (by simpa using hpow_one)
  · intro ht_eq
    -- Substituting `t = 1` collapses both powers in the profile.
    simp [ht_eq]

end Real
