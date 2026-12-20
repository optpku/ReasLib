/-
Copyright (c) 2026 Yuanhe Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, lean-stat-learning-theory, Yuanhe Zhang, Jason D. Lee, Fanghui Liu
Source: https://github.com/YuanheZ/lean-stat-learning-theory
-/
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Two-Point Inequality and Rothaus Lemma

This file bounds the two-point Jensen gap for `x ↦ x * log x` and develops the
entropy and square-root comparison profiles used in the Bernoulli and Gaussian
log-Sobolev inequalities. The gap is the average of the two function values
minus the function value at their midpoint. The file also proves nonnegativity and
joint midpoint convexity of this gap on nonnegative pairs.

## Main results

* `two_point_inequality` bounds the negative of the Jensen gap above by
  `(√a - √b)²/2` for positive weights `a` and `b`.
* `two_point_entropy_lower_bound` bounds the same gap below by
  `−(√a - √b)²/2` for positive weights.
* `rothaus_lemma` bounds the gap above by `(√a - √b)²/2` for positive weights.
  `two_point_entropy_le_sq_sqrt_sub_of_nonneg` gives the same bound for
  nonnegative weights, including zero.

-/

open Real Set Filter
open scoped BigOperators Topology

noncomputable section

namespace LogSobolev

/-!
## Part 1: Basic helper functions and their properties
-/

/-- The positive-shift logarithmic profile `g₊(t) = (1 + t) * log (1 + t)` for real `t`. -/
def gPlus (t : ℝ) : ℝ := (1 + t) * log (1 + t)

/-- The negative-shift logarithmic profile `g₋(t) = (1 - t) * log (1 - t)` for real `t`. -/
def gMinus (t : ℝ) : ℝ := (1 - t) * log (1 - t)

/-- The centered entropy profile `φ(t) = (1+t) log (1+t) + (1-t) log (1-t)` for real `t`. -/
def phi (t : ℝ) : ℝ := gPlus t + gMinus t

/-!
## Part 2: Values at zero
-/

/-- The positive-shift logarithmic profile vanishes at zero. -/
@[simp] theorem gPlus_zero : gPlus 0 = 0 := by simp [gPlus]

/-- The negative-shift logarithmic profile vanishes at zero. -/
@[simp] theorem gMinus_zero : gMinus 0 = 0 := by simp [gMinus]

/-- The centered entropy profile vanishes at zero. -/
@[simp] theorem phi_zero : phi 0 = 0 := by simp [phi]

/-!
## Part 3: Symmetry
-/

/-- The centered entropy profile is even on the real line. -/
theorem phi_neg (t : ℝ) : phi (-t) = phi t := by
  simp only [phi, gPlus, gMinus]
  ring_nf

/-!
## Part 4: Differentiability of components
-/

/-- The positive-shift logarithmic profile is differentiable for `t > -1`. -/
theorem differentiableAt_gPlus {t : ℝ} (ht : -1 < t) : DifferentiableAt ℝ gPlus t := by
  unfold gPlus
  have h : 0 < 1 + t := by linarith
  have h1 : DifferentiableAt ℝ (fun s => 1 + s) t := differentiableAt_id.const_add 1
  have h2 : DifferentiableAt ℝ (fun s => log (1 + s)) t :=
    (differentiableAt_log h.ne').comp t h1
  exact h1.mul h2

/-- The negative-shift logarithmic profile is differentiable for `t < 1`. -/
theorem differentiableAt_gMinus {t : ℝ} (ht : t < 1) : DifferentiableAt ℝ gMinus t := by
  unfold gMinus
  have h : 0 < 1 - t := by linarith
  have h1 : DifferentiableAt ℝ (fun s => 1 - s) t := differentiableAt_id.const_sub 1
  have h2 : DifferentiableAt ℝ (fun s => log (1 - s)) t :=
    (differentiableAt_log h.ne').comp t h1
  exact h1.mul h2

/-- The centered entropy profile is differentiable on `(-1, 1)`. -/
theorem differentiableAt_phi {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : DifferentiableAt ℝ phi t := by
  unfold phi
  exact (differentiableAt_gPlus ht.1).add (differentiableAt_gMinus ht.2)

/-!
## Part 5: First derivatives
-/

/-- The positive-shift profile has derivative `log (1+t) + 1` for `t > -1`. -/
theorem deriv_gPlus {t : ℝ} (ht : -1 < t) : deriv gPlus t = log (1 + t) + 1 := by
  unfold gPlus
  have h : 0 < 1 + t := by linarith
  have h1 : DifferentiableAt ℝ (fun s => 1 + s) t := differentiableAt_id.const_add 1
  have h2 : DifferentiableAt ℝ (fun s => log (1 + s)) t :=
    (differentiableAt_log h.ne').comp t h1
  -- Apply deriv_mul with explicit equality
  have h_deriv : deriv (fun t => (1 + t) * log (1 + t)) t =
      deriv (fun s => 1 + s) t * log (1 + t) + (1 + t) * deriv (fun s => log (1 + s)) t :=
    deriv_mul h1 h2
  rw [h_deriv]
  -- Derivative of (1 + s) is 1
  have d1 : deriv (fun s => 1 + s) t = 1 := by
    have hd : HasDerivAt (fun s => 1 + s) 1 t := by
      simpa [id] using (hasDerivAt_id t).const_add (1 : ℝ)
    exact hd.deriv
  -- Derivative of log(1 + s) using chain rule
  have d2 : deriv (fun s => log (1 + s)) t = 1 / (1 + t) := by
    rw [deriv.log h1 h.ne', d1]
  rw [d1, d2]
  field_simp

/-- The negative-shift profile has derivative `-log (1-t) - 1` for `t < 1`. -/
theorem deriv_gMinus {t : ℝ} (ht : t < 1) : deriv gMinus t = -log (1 - t) - 1 := by
  unfold gMinus
  have h : 0 < 1 - t := by linarith
  have h1 : DifferentiableAt ℝ (fun s => 1 - s) t := differentiableAt_id.const_sub 1
  have h2 : DifferentiableAt ℝ (fun s => log (1 - s)) t :=
    (differentiableAt_log h.ne').comp t h1
  -- Apply deriv_mul with explicit equality
  have h_deriv : deriv (fun t => (1 - t) * log (1 - t)) t =
      deriv (fun s => 1 - s) t * log (1 - t) + (1 - t) * deriv (fun s => log (1 - s)) t :=
    deriv_mul h1 h2
  rw [h_deriv]
  -- Derivative of (1 - s) is -1
  have d1 : deriv (fun s => 1 - s) t = -1 := by
    have hd : HasDerivAt (fun s => 1 - s) (-1) t := by
      simpa [id] using (hasDerivAt_id t).const_sub (1 : ℝ)
    exact hd.deriv
  -- Derivative of log(1 - s) using chain rule
  have d2 : deriv (fun s => log (1 - s)) t = -1 / (1 - t) := by
    rw [deriv.log h1 h.ne', d1]
  rw [d1, d2]
  field_simp
  ring

/-- On `(-1, 1)`, the centered entropy profile has derivative `log (1+t) - log (1-t)`. -/
theorem deriv_phi {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    deriv phi t = log (1 + t) - log (1 - t) := by
  unfold phi
  have h_deriv : deriv (fun t => gPlus t + gMinus t) t =
      deriv gPlus t + deriv gMinus t :=
    deriv_add (differentiableAt_gPlus ht.1) (differentiableAt_gMinus ht.2)
  rw [h_deriv, deriv_gPlus ht.1, deriv_gMinus ht.2]
  ring

/-- The first derivative of the centered entropy profile vanishes at zero. -/
theorem deriv_phi_zero : deriv phi 0 = 0 := by
  have h : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [deriv_phi h]
  simp

/-!
## Part 6: Second derivatives
-/

/-- The positive-shift profile has second derivative `1 / (1+t)` for `t > -1`. -/
theorem deriv_deriv_gPlus {t : ℝ} (ht : -1 < t) : deriv (deriv gPlus) t = 1 / (1 + t) := by
  have h : 0 < 1 + t := by linarith
  have hdiff : (fun s => deriv gPlus s) =ᶠ[𝓝 t] (fun s => log (1 + s) + 1) := by
    have hopen : Ioi (-1 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds ht
    filter_upwards [hopen] with s hs
    exact deriv_gPlus hs
  rw [Filter.EventuallyEq.deriv_eq hdiff]
  have h1 : DifferentiableAt ℝ (fun s => 1 + s) t := differentiableAt_id.const_add 1
  have hlog_diff : DifferentiableAt ℝ (fun s => log (1 + s)) t := (differentiableAt_log h.ne').comp t h1
  have h_deriv_add : deriv (fun s => log (1 + s) + 1) t =
      deriv (fun s => log (1 + s)) t + deriv (fun _ => (1 : ℝ)) t :=
    deriv_add hlog_diff (differentiableAt_const 1)
  rw [h_deriv_add]
  simp only [deriv_const, add_zero]
  rw [deriv.log h1 h.ne']
  have d1 : deriv (fun s => 1 + s) t = 1 := by
    have hd : HasDerivAt (fun s => 1 + s) 1 t := by
      simpa [id] using (hasDerivAt_id t).const_add (1 : ℝ)
    exact hd.deriv
  rw [d1]

/-- The negative-shift profile has second derivative `1 / (1-t)` for `t < 1`. -/
theorem deriv_deriv_gMinus {t : ℝ} (ht : t < 1) : deriv (deriv gMinus) t = 1 / (1 - t) := by
  have h : 0 < 1 - t := by linarith
  have hdiff : (fun s => deriv gMinus s) =ᶠ[𝓝 t] (fun s => -log (1 - s) - 1) := by
    have hopen : Iio (1 : ℝ) ∈ 𝓝 t := Iio_mem_nhds ht
    filter_upwards [hopen] with s hs
    exact deriv_gMinus hs
  rw [Filter.EventuallyEq.deriv_eq hdiff]
  have h1 : DifferentiableAt ℝ (fun s => 1 - s) t := differentiableAt_id.const_sub 1
  have hlog_diff : DifferentiableAt ℝ (fun s => log (1 - s)) t := (differentiableAt_log h.ne').comp t h1
  have h_deriv_sub : deriv (fun s => -log (1 - s) - 1) t =
      deriv (fun y => -log (1 - y)) t - deriv (fun _ => (1 : ℝ)) t :=
    deriv_sub hlog_diff.neg (differentiableAt_const 1)
  rw [h_deriv_sub]
  simp only [deriv_const, sub_zero]
  have hd_neg : deriv (fun y => -log (1 - y)) t = -deriv (fun s => log (1 - s)) t :=
    hlog_diff.hasDerivAt.neg.deriv
  rw [hd_neg, deriv.log h1 h.ne']
  have d1 : deriv (fun s => 1 - s) t = -1 := by
    have hd : HasDerivAt (fun s => 1 - s) (-1) t := by
      simpa [id] using (hasDerivAt_id t).const_sub (1 : ℝ)
    exact hd.deriv
  rw [d1]
  ring

/-- On `(-1, 1)`, the centered entropy profile has second derivative `2 / (1-t²)`. -/
theorem deriv2_phi {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    deriv (deriv phi) t = 2 / (1 - t^2) := by
  have h1 : 0 < 1 + t := by linarith [ht.1]
  have h2 : 0 < 1 - t := by linarith [ht.2]
  have hdiff : (fun s => deriv phi s) =ᶠ[𝓝 t] (fun s => log (1 + s) - log (1 - s)) := by
    have hopen : Ioo (-1 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    filter_upwards [hopen] with s hs
    exact deriv_phi hs
  rw [Filter.EventuallyEq.deriv_eq hdiff]
  have hd1 : DifferentiableAt ℝ (fun s => 1 + s) t := differentiableAt_id.const_add 1
  have hd2 : DifferentiableAt ℝ (fun s => 1 - s) t := differentiableAt_id.const_sub 1
  have hlog1_diff : DifferentiableAt ℝ (fun s => log (1 + s)) t := (differentiableAt_log h1.ne').comp t hd1
  have hlog2_diff : DifferentiableAt ℝ (fun s => log (1 - s)) t := (differentiableAt_log h2.ne').comp t hd2
  have h_deriv_sub : deriv (fun s => log (1 + s) - log (1 - s)) t =
      deriv (fun s => log (1 + s)) t - deriv (fun s => log (1 - s)) t :=
    deriv_sub hlog1_diff hlog2_diff
  rw [h_deriv_sub, deriv.log hd1 h1.ne', deriv.log hd2 h2.ne']
  have dd1 : deriv (fun s => 1 + s) t = 1 := by
    have hd : HasDerivAt (fun s => 1 + s) 1 t := by
      simpa [id] using (hasDerivAt_id t).const_add (1 : ℝ)
    exact hd.deriv
  have dd2 : deriv (fun s => 1 - s) t = -1 := by
    have hd : HasDerivAt (fun s => 1 - s) (-1) t := by
      simpa [id] using (hasDerivAt_id t).const_sub (1 : ℝ)
    exact hd.deriv
  rw [dd1, dd2]
  have h3 : (1 : ℝ) - t ^ 2 = (1 + t) * (1 - t) := by ring
  rw [h3]
  field_simp [h1.ne', h2.ne']
  ring

/-!
## Part 7: Key bound on second derivative
-/

/-- The centered entropy profile has second derivative at least `2` on `(-1, 1)`. -/
theorem deriv2_phi_ge_two {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    2 ≤ deriv (deriv phi) t := by
  rw [deriv2_phi ht]
  have h : 0 < 1 - t^2 := by nlinarith [ht.1, ht.2, sq_nonneg t]
  have h' : 1 - t^2 ≤ 1 := by nlinarith [sq_nonneg t]
  have h1 : 1 ≤ 1 / (1 - t^2) := one_le_div h |>.mpr h'
  calc 2 = 2 * 1 := by ring
    _ ≤ 2 * (1 / (1 - t^2)) := by nlinarith
    _ = 2 / (1 - t^2) := by ring

/-!
## Part 8: Nonnegativity of φ
-/

/-- φ(t) ≥ 0 for t ∈ (-1, 1).
    Proof: φ is strictly convex with minimum at 0 where φ(0) = 0. -/
theorem phi_nonneg {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 ≤ phi t := by
  -- φ(t) ≥ 0 follows from strict convexity: φ''(t) > 0, φ(0) = 0, φ'(0) = 0
  -- The minimum of a strictly convex function is where the derivative vanishes
  -- Since φ'(0) = 0, t = 0 is the minimum, and φ(0) = 0, so φ(t) ≥ 0
  by_cases ht0 : t = 0
  · simp [ht0]
  -- For t ≠ 0, use that φ is strictly increasing for t > 0 and strictly decreasing for t < 0
  -- (since φ'(t) = log(1+t) - log(1-t) which is positive for t > 0 and negative for t < 0)
  rcases lt_trichotomy t 0 with ht_neg | ht_zero | ht_pos
  · -- Case t < 0: φ'(t) < 0, so φ is decreasing. Since t < 0 and φ(0) = 0, we have φ(t) > φ(0) = 0
    -- Use MVT: φ(0) - φ(t) = φ'(ξ) * (0 - t) for some ξ ∈ (t, 0)
    have hcont : ContinuousOn phi (Icc t 0) := by
      intro x hx
      have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1, hx.1], by linarith [hx.2]⟩
      exact (differentiableAt_phi hx_mem).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ phi (Ioo t 0) := by
      intro x hx
      have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1, hx.1], by linarith [hx.2]⟩
      exact (differentiableAt_phi hx_mem).differentiableWithinAt
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope phi (by linarith : t < 0) hcont hdiff
    rw [phi_zero] at hξ_eq
    have hξ_in : ξ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1, hξ_mem.1], by linarith [hξ_mem.2]⟩
    have hderiv_ξ : deriv phi ξ < 0 := by
      rw [deriv_phi hξ_in]
      have h1' : 0 < 1 + ξ := by linarith [hξ_in.1]
      have hξ_neg : ξ < 0 := hξ_mem.2
      have : log (1 + ξ) < log (1 - ξ) := by
        apply log_lt_log h1'
        linarith
      linarith
    have ht_ne : t ≠ 0 := by linarith
    have hphi_eq : phi t = deriv phi ξ * t := by
      have h := hξ_eq
      field_simp [ht_ne] at h
      -- h : deriv phi ξ * t = phi t
      linarith
    rw [hphi_eq]
    -- deriv phi ξ < 0 and t < 0, so their product is positive
    exact le_of_lt (mul_pos_of_neg_of_neg hderiv_ξ ht_neg)
  · exact absurd ht_zero ht0
  · -- Case t > 0: φ'(t) > 0, so φ is increasing. Use MVT similarly.
    have hcont : ContinuousOn phi (Icc 0 t) := by
      intro x hx
      have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [ht.2, hx.2]⟩
      exact (differentiableAt_phi hx_mem).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ phi (Ioo 0 t) := by
      intro x hx
      have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [ht.2, hx.2]⟩
      exact (differentiableAt_phi hx_mem).differentiableWithinAt
    obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope phi ht_pos hcont hdiff
    rw [phi_zero] at hξ_eq
    have hξ_in : ξ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hξ_mem.1], by linarith [ht.2, hξ_mem.2]⟩
    have hderiv_ξ : 0 < deriv phi ξ := by
      rw [deriv_phi hξ_in]
      have h2' : 0 < 1 - ξ := by linarith [hξ_in.2]
      have hξ_pos : 0 < ξ := hξ_mem.1
      have : log (1 - ξ) < log (1 + ξ) := by
        apply log_lt_log h2'
        linarith
      linarith
    -- From hξ_eq: deriv phi ξ = (phi t - 0) / (t - 0)
    -- Multiply both sides by t to get: deriv phi ξ * t = phi t
    have ht_ne : t ≠ 0 := by linarith
    have hphi_eq : phi t = deriv phi ξ * t := by
      have h := hξ_eq
      field_simp [ht_ne] at h
      -- h : deriv phi ξ * t = phi t
      linarith
    rw [hphi_eq]
    exact le_of_lt (mul_pos hderiv_ξ ht_pos)

/-!
## Part 9: Main Two-Point Inequality
-/

/-- For positive weights `a` and `b`, the negative of the midpoint Jensen gap
for `x ↦ x * log x` is at most half the squared difference of their square roots. -/
theorem two_point_inequality {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) / 2 * log ((a + b) / 2) - (a * log a + b * log b) / 2
    ≤ (sqrt a - sqrt b) ^ 2 / 2 := by
  have hLHS_le_zero : (a + b) / 2 * log ((a + b) / 2) - (a * log a + b * log b) / 2 ≤ 0 := by
    -- Use convexity of x*log(x) on [0, ∞)
    have hconv := Real.convexOn_mul_log
    -- For the midpoint with weights 1/2 and 1/2
    have ha_mem : a ∈ Set.Ici (0 : ℝ) := le_of_lt ha
    have hb_mem : b ∈ Set.Ici (0 : ℝ) := le_of_lt hb
    have hw1 : (0 : ℝ) ≤ 1/2 := by norm_num
    have hw2 : (0 : ℝ) ≤ 1/2 := by norm_num
    have hsum : (1/2 : ℝ) + 1/2 = 1 := by norm_num
    -- Apply convexity definition
    have hconvex := hconv.2 ha_mem hb_mem hw1 hw2 hsum
    simp only [smul_eq_mul] at hconvex
    -- hconvex : (1/2 * a + 1/2 * b) * log(1/2 * a + 1/2 * b) ≤ 1/2 * (a * log a) + 1/2 * (b * log b)
    have hmid' : 1/2 * a + 1/2 * b = (a + b) / 2 := by ring
    rw [hmid'] at hconvex
    have hrhs : 1/2 * (a * log a) + 1/2 * (b * log b) = (a * log a + b * log b) / 2 := by ring
    rw [hrhs] at hconvex
    linarith
  have hRHS_ge_zero : 0 ≤ (sqrt a - sqrt b) ^ 2 / 2 := by
    apply div_nonneg
    · exact sq_nonneg _
    · norm_num
  linarith

/-- For positive weights `a` and `b`, the midpoint Jensen gap for `x ↦ x * log x`
is at least the negative of half the squared difference of their square roots. -/
theorem two_point_entropy_lower_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -(sqrt a - sqrt b)^2 / 2 ≤
    (a * log a + b * log b) / 2 - (a + b) / 2 * log ((a + b) / 2) := by
  have h := two_point_inequality ha hb
  linarith

/-!
## Part 10: The Rothaus Lemma
-/

/-- For `t ∈ (-1, 1)`, the squared difference of `√(1+t)` and `√(1-t)` equals
`2 - 2√(1-t²)`. -/
theorem sqrt_diff_sq_eq {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    (sqrt (1 + t) - sqrt (1 - t))^2 = 2 - 2 * sqrt (1 - t^2) := by
  have h1 : 0 ≤ 1 + t := by linarith [ht.1]
  have h2 : 0 ≤ 1 - t := by linarith [ht.2]
  rw [sub_sq, sq_sqrt h1, sq_sqrt h2]
  -- Goal: 1 + t - 2 * √(1+t) * √(1-t) + (1 - t) = 2 - 2 * √(1 - t²)
  have hsqrt_mul : sqrt (1 + t) * sqrt (1 - t) = sqrt ((1 + t) * (1 - t)) :=
    (sqrt_mul h1 (1 - t)).symm
  have hmul : (1 + t) * (1 - t) = 1 - t^2 := by ring
  calc 1 + t - 2 * sqrt (1 + t) * sqrt (1 - t) + (1 - t)
      = 2 - 2 * (sqrt (1 + t) * sqrt (1 - t)) := by ring
    _ = 2 - 2 * sqrt ((1 + t) * (1 - t)) := by rw [hsqrt_mul]
    _ = 2 - 2 * sqrt (1 - t^2) := by rw [hmul]

/-- The Rothaus defect `2 - 2√(1-t²) - φ(t)` is the square-root comparison profile
minus the centered entropy profile at a real input `t`. -/
def rothausDefect (t : ℝ) : ℝ := 2 - 2 * sqrt (1 - t^2) - phi t

/-- The Rothaus defect vanishes at zero. -/
@[simp] theorem rothausDefect_zero : rothausDefect 0 = 0 := by
  simp only [rothausDefect, sq, mul_zero, sub_zero, sqrt_one, mul_one, sub_self, phi_zero]

/-- The square-root comparison profile `s(t) = 2 - 2√(1-t²)` for real `t`. -/
def sqrtTerm (t : ℝ) : ℝ := 2 - 2 * sqrt (1 - t^2)

/-- The square-root comparison profile vanishes at zero. -/
@[simp] theorem sqrtTerm_zero : sqrtTerm 0 = 0 := by
  simp [sqrtTerm]

/-- The square-root profile has derivative `2t / √(1-t²)` on `(-1, 1)`. -/
theorem deriv_sqrtTerm {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    deriv sqrtTerm t = 2 * t / sqrt (1 - t^2) := by
  have h1 : 0 < 1 - t^2 := by nlinarith [ht.1, ht.2, sq_nonneg t]
  unfold sqrtTerm
  have hd1 : DifferentiableAt ℝ (fun s => 1 - s^2) t := by
    apply DifferentiableAt.sub
    · exact differentiableAt_const 1
    · exact differentiableAt_pow 2
  have hd2 : DifferentiableAt ℝ (fun s => sqrt (1 - s^2)) t :=
    hd1.sqrt h1.ne'
  -- Compute the derivative using the chain rule
  have h_deriv : deriv (fun s => 2 - 2 * sqrt (1 - s^2)) t =
      deriv (fun _ => (2 : ℝ)) t - deriv (fun s => 2 * sqrt (1 - s^2)) t := by
    have hd_const : DifferentiableAt ℝ (fun _ : ℝ => (2 : ℝ)) t := differentiableAt_const 2
    have hd_mul : DifferentiableAt ℝ (fun s => 2 * sqrt (1 - s^2)) t := hd2.const_mul 2
    exact deriv_sub hd_const hd_mul
  -- Explicitly compute deriv (fun s => 1 - s^2) t
  have hd_inner_val : deriv (fun s => 1 - s^2) t = -2 * t := by
    have hd_const : DifferentiableAt ℝ (fun _ : ℝ => (1 : ℝ)) t := differentiableAt_const 1
    have hd_pow : DifferentiableAt ℝ (fun s => s^2) t := differentiableAt_pow 2
    have h_sub_deriv : deriv (fun s => 1 - s^2) t = deriv (fun _ => (1 : ℝ)) t - deriv (fun s => s^2) t :=
      deriv_sub hd_const hd_pow
    -- Compute deriv (fun s => s^2) t explicitly using HasDerivAt
    have hd_sq : deriv (fun s : ℝ => s^2) t = 2 * t := by
      have h := hasDerivAt_pow 2 t
      rw [h.deriv]
      ring
    rw [h_sub_deriv, deriv_const, hd_sq]
    ring
  rw [h_deriv, deriv_const, deriv_const_mul _ hd2, deriv_sqrt hd1 h1.ne', hd_inner_val]
  field_simp [(sqrt_pos.mpr h1).ne']
  ring

/-- sqrtTerm is nonnegative for all reals (minimum value 0 at t = 0) -/
theorem sqrtTerm_ge_zero (t : ℝ) : 0 ≤ sqrtTerm t := by
  unfold sqrtTerm
  have h' : sqrt (1 - t^2) ≤ 1 := by
    rw [sqrt_le_one]
    nlinarith [sq_nonneg t]
  linarith

/-- The derivative of sqrtTerm at 0 is 0 -/
theorem deriv_sqrtTerm_zero : deriv sqrtTerm 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [deriv_sqrtTerm h0]
  simp

/-- Differentiability of rothausDefect on (-1, 1) -/
theorem differentiableAt_rothausDefect {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ rothausDefect t := by
  unfold rothausDefect
  have h1 : 0 < 1 - t^2 := by nlinarith [ht.1, ht.2, sq_nonneg t]
  have hd1 : DifferentiableAt ℝ (fun s => 2 - 2 * sqrt (1 - s^2)) t := by
    have h' : DifferentiableAt ℝ (fun s => 1 - s^2) t :=
      differentiableAt_const 1 |>.sub (differentiableAt_pow 2)
    exact (differentiableAt_const 2).sub (h'.sqrt h1.ne' |>.const_mul 2)
  exact hd1.sub (differentiableAt_phi ht)

/-- On `(-1, 1)`, the Rothaus defect has derivative
`2t / √(1-t²) - (log (1+t) - log (1-t))`. -/
theorem deriv_rothausDefect {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    deriv rothausDefect t = 2 * t / sqrt (1 - t^2) - (log (1 + t) - log (1 - t)) := by
  unfold rothausDefect
  have h1 : 0 < 1 - t^2 := by nlinarith [ht.1, ht.2, sq_nonneg t]
  have hd1 : DifferentiableAt ℝ (fun s => 2 - 2 * sqrt (1 - s^2)) t := by
    have h' : DifferentiableAt ℝ (fun s => 1 - s^2) t :=
      differentiableAt_const 1 |>.sub (differentiableAt_pow 2)
    exact (differentiableAt_const 2).sub (h'.sqrt h1.ne' |>.const_mul 2)
  -- Compute the derivative as difference of derivatives
  have h_deriv : deriv (fun s => 2 - 2 * sqrt (1 - s^2) - phi s) t =
      deriv (fun s => 2 - 2 * sqrt (1 - s^2)) t - deriv phi t :=
    deriv_sub hd1 (differentiableAt_phi ht)
  rw [h_deriv]
  -- deriv sqrtTerm = 2t/√(1-t²) and deriv phi = log(1+t) - log(1-t)
  have h_sqrtTerm_eq : deriv (fun s => 2 - 2 * sqrt (1 - s^2)) t = deriv sqrtTerm t := by
    have : (fun s => 2 - 2 * sqrt (1 - s^2)) = sqrtTerm := by ext s; simp only [sqrtTerm]
    rw [this]
  rw [h_sqrtTerm_eq, deriv_sqrtTerm ht, deriv_phi ht]

/-- The derivative of rothausDefect at 0 is 0 -/
theorem deriv_rothausDefect_zero : deriv rothausDefect 0 = 0 := by
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [deriv_rothausDefect h0]
  simp

/-- On `(-1, 1)`, the square-root profile has second derivative
`2 / (1-t²) ^ (3/2)`. -/
theorem deriv2_sqrtTerm {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    deriv (deriv sqrtTerm) t = 2 / (1 - t^2) * (1 / sqrt (1 - t^2)) := by
  have h1 : 0 < 1 - t^2 := by nlinarith [ht.1, ht.2, sq_nonneg t]
  -- First, establish that deriv sqrtTerm is 2s/√(1-s²) in a neighborhood
  have hdiff : (fun s => deriv sqrtTerm s) =ᶠ[𝓝 t] (fun s => 2 * s / sqrt (1 - s^2)) := by
    have hopen : Ioo (-1 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    filter_upwards [hopen] with s hs
    exact deriv_sqrtTerm hs
  -- Use the filter equality to compute the second derivative
  have hderiv_eq : deriv (deriv sqrtTerm) t = deriv (fun s => 2 * s / sqrt (1 - s^2)) t :=
    Filter.EventuallyEq.deriv_eq hdiff
  -- Compute d/ds[2s/√(1-s²)]
  have hd_inner : DifferentiableAt ℝ (fun s => 1 - s^2) t :=
    differentiableAt_const 1 |>.sub (differentiableAt_pow 2)
  have hd_sqrt : DifferentiableAt ℝ (fun s => sqrt (1 - s^2)) t := hd_inner.sqrt h1.ne'
  have hd_num : DifferentiableAt ℝ (fun s => (2 : ℝ) * s) t :=
    differentiableAt_const (2 : ℝ) |>.mul differentiableAt_id
  -- Apply deriv_div with explicit equality
  have h_deriv_div : deriv (fun s => 2 * s / sqrt (1 - s^2)) t =
      (deriv (fun s => (2 : ℝ) * s) t * sqrt (1 - t^2) -
       (2 : ℝ) * t * deriv (fun s => sqrt (1 - s^2)) t) / (sqrt (1 - t^2))^2 :=
    deriv_div hd_num hd_sqrt (sqrt_ne_zero'.mpr h1)
  rw [hderiv_eq, h_deriv_div]
  -- Simplify the derivatives
  have d_num : deriv (fun s => (2 : ℝ) * s) t = 2 := by
    have : deriv (fun s => (2 : ℝ) * s) t = 2 * deriv id t := deriv_const_mul 2 differentiableAt_id
    simp [this]
  have d_inner : deriv (fun s => 1 - s^2) t = -2 * t := by
    have hd_const : DifferentiableAt ℝ (fun _ : ℝ => (1 : ℝ)) t := differentiableAt_const 1
    have hd_pow : DifferentiableAt ℝ (fun s => s^2) t := differentiableAt_pow 2
    have h_sub_deriv : deriv (fun s => 1 - s^2) t = deriv (fun _ => (1 : ℝ)) t - deriv (fun s => s^2) t :=
      deriv_sub hd_const hd_pow
    have hd_sq : deriv (fun s : ℝ => s^2) t = 2 * t := by
      have h := hasDerivAt_pow 2 t
      rw [h.deriv]
      ring
    rw [h_sub_deriv, deriv_const, hd_sq]
    ring
  have d_sqrt : deriv (fun s => sqrt (1 - s^2)) t = -t / sqrt (1 - t^2) := by
    rw [deriv_sqrt hd_inner h1.ne', d_inner]
    field_simp [(sqrt_pos.mpr h1).ne']
  rw [d_num, d_sqrt]
  field_simp [(sqrt_pos.mpr h1).ne']
  -- Goal: (1 - t ^ 2) * (√(1 - t ^ 2) ^ 2 - -t ^ 2) = √(1 - t ^ 2) ^ 2
  -- Using √(1 - t ^ 2) ^ 2 = 1 - t ^ 2 since h1 : 0 < 1 - t^2
  have hsq : sqrt (1 - t^2) ^ 2 = 1 - t^2 := sq_sqrt h1.le
  rw [hsq]
  ring

/-- On `(-1, 1)`, the Rothaus defect has nonnegative second derivative
`2/(1-t²)^(3/2) - 2/(1-t²) = 2/(1-t²) · (1/√(1-t²) - 1)`. -/
theorem deriv2_rothausDefect_nonneg {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    0 ≤ deriv (deriv rothausDefect) t := by
  have h1 : 0 < 1 - t^2 := by nlinarith [ht.1, ht.2, sq_nonneg t]
  have hsqrt_pos : 0 < sqrt (1 - t^2) := sqrt_pos.mpr h1
  have hsqrt_le_one : sqrt (1 - t^2) ≤ 1 := by
    rw [sqrt_le_one]
    nlinarith [sq_nonneg t]
  -- Compute deriv (deriv rothausDefect) = deriv (deriv sqrtTerm) - deriv (deriv phi)
  have heq : (fun s => deriv rothausDefect s) =ᶠ[𝓝 t]
      (fun s => deriv sqrtTerm s - deriv phi s) := by
    have hopen : Ioo (-1 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    filter_upwards [hopen] with s hs
    rw [deriv_rothausDefect hs, deriv_sqrtTerm hs, deriv_phi hs]
  -- Use the filter equality to compute the second derivative
  have hderiv_eq : deriv (deriv rothausDefect) t =
      deriv (fun s => deriv sqrtTerm s - deriv phi s) t :=
    Filter.EventuallyEq.deriv_eq heq
  -- Need differentiability of deriv sqrtTerm and deriv phi
  have hd_sqrtTerm' : DifferentiableAt ℝ (deriv sqrtTerm) t := by
    have hopen : Ioo (-1 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    have heq2 : (fun s => deriv sqrtTerm s) =ᶠ[𝓝 t] (fun s => 2 * s / sqrt (1 - s^2)) := by
      filter_upwards [hopen] with s hs; exact deriv_sqrtTerm hs
    have hd_num : DifferentiableAt ℝ (fun s => (2 : ℝ) * s) t :=
      differentiableAt_const (2 : ℝ) |>.mul differentiableAt_id
    have hd_inner : DifferentiableAt ℝ (fun s => 1 - s^2) t :=
      differentiableAt_const 1 |>.sub (differentiableAt_pow 2)
    have hdiff_rhs : DifferentiableAt ℝ (fun s => 2 * s / sqrt (1 - s^2)) t :=
      hd_num.div (hd_inner.sqrt h1.ne') (sqrt_ne_zero'.mpr h1)
    exact hdiff_rhs.congr_of_eventuallyEq heq2
  have hd_phi' : DifferentiableAt ℝ (deriv phi) t := by
    have hopen : Ioo (-1 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
    have heq2 : (fun s => deriv phi s) =ᶠ[𝓝 t] (fun s => log (1 + s) - log (1 - s)) := by
      filter_upwards [hopen] with s hs; exact deriv_phi hs
    have h1p : 0 < 1 + t := by linarith [ht.1]
    have h1m : 0 < 1 - t := by linarith [ht.2]
    have hd1 : DifferentiableAt ℝ (fun s => 1 + s) t := differentiableAt_id.const_add 1
    have hd2 : DifferentiableAt ℝ (fun s => 1 - s) t := differentiableAt_id.const_sub 1
    have hdiff_rhs : DifferentiableAt ℝ (fun s => log (1 + s) - log (1 - s)) t :=
      ((differentiableAt_log h1p.ne').comp t hd1).sub ((differentiableAt_log h1m.ne').comp t hd2)
    exact hdiff_rhs.congr_of_eventuallyEq heq2
  -- Apply deriv_sub and the second derivative formulas
  have hderiv_sub : deriv (fun s => deriv sqrtTerm s - deriv phi s) t =
      deriv (deriv sqrtTerm) t - deriv (deriv phi) t :=
    deriv_sub hd_sqrtTerm' hd_phi'
  rw [hderiv_eq, hderiv_sub, deriv2_sqrtTerm ht, deriv2_phi ht]
  -- Goal: 0 ≤ 2/(1-t²) * (1/√(1-t²)) - 2/(1-t²)
  --     = 2/(1-t²) * (1/√(1-t²) - 1)
  have hfactor : 2 / (1 - t^2) * (1 / sqrt (1 - t^2)) - 2 / (1 - t^2) =
      2 / (1 - t^2) * (1 / sqrt (1 - t^2) - 1) := by
    field_simp [h1.ne', hsqrt_pos.ne']
  rw [hfactor]
  apply mul_nonneg
  · exact div_nonneg (by norm_num : (0 : ℝ) ≤ 2) h1.le
  · rw [sub_nonneg, one_le_div hsqrt_pos]
    exact hsqrt_le_one

/-- Differentiability of deriv rothausDefect on (-1, 1) -/
theorem differentiableAt_deriv_rothausDefect {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    DifferentiableAt ℝ (deriv rothausDefect) t := by
  have h1 : 0 < 1 - t^2 := by nlinarith [ht.1, ht.2, sq_nonneg t]
  have hopen : Ioo (-1 : ℝ) 1 ∈ 𝓝 t := Ioo_mem_nhds ht.1 ht.2
  have heq : (fun s => deriv rothausDefect s) =ᶠ[𝓝 t]
      (fun s => 2 * s / sqrt (1 - s^2) - (log (1 + s) - log (1 - s))) := by
    filter_upwards [hopen] with s hs
    rw [deriv_rothausDefect hs]
  have h1p : 0 < 1 + t := by linarith [ht.1]
  have h1m : 0 < 1 - t := by linarith [ht.2]
  have hd_num : DifferentiableAt ℝ (fun s => (2 : ℝ) * s) t :=
    differentiableAt_const (2 : ℝ) |>.mul differentiableAt_id
  have hd_inner : DifferentiableAt ℝ (fun s => 1 - s^2) t :=
    differentiableAt_const 1 |>.sub (differentiableAt_pow 2)
  have hd1 : DifferentiableAt ℝ (fun s => 1 + s) t := differentiableAt_id.const_add 1
  have hd2 : DifferentiableAt ℝ (fun s => 1 - s) t := differentiableAt_id.const_sub 1
  have hdiff_rhs : DifferentiableAt ℝ (fun s => 2 * s / sqrt (1 - s^2) - (log (1 + s) - log (1 - s))) t :=
    (hd_num.div (hd_inner.sqrt h1.ne') (sqrt_ne_zero'.mpr h1)).sub
      (((differentiableAt_log h1p.ne').comp t hd1).sub ((differentiableAt_log h1m.ne').comp t hd2))
  exact hdiff_rhs.congr_of_eventuallyEq heq

/-- On `(-1, 1)`, the Rothaus defect is nonnegative, so `φ(t) ≤ 2 - 2√(1-t²)`. -/
theorem rothausDefect_nonneg {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 ≤ rothausDefect t := by
  by_cases ht0 : t = 0
  · simp [ht0]
  -- For t ≠ 0, use MVT twice
  rcases lt_trichotomy t 0 with ht_neg | ht_zero | ht_pos
  · -- Case t < 0: use MVT on [t, 0]
    have hcont : ContinuousOn rothausDefect (Icc t 0) := by
      intro x hx
      have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1, hx.1], by linarith [hx.2]⟩
      exact (differentiableAt_rothausDefect hx_mem).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ rothausDefect (Ioo t 0) := by
      intro x hx
      have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1, hx.1], by linarith [hx.2]⟩
      exact (differentiableAt_rothausDefect hx_mem).differentiableWithinAt
    obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_deriv_eq_slope rothausDefect ht_neg hcont hdiff
    simp only [rothausDefect_zero] at hξ₁_eq
    -- rothausDefect(0) - rothausDefect(t) = deriv rothausDefect(ξ₁) * (0 - t)
    -- So rothausDefect(t) = -deriv rothausDefect(ξ₁) * (-t) = deriv rothausDefect(ξ₁) * t
    -- Now apply MVT again to deriv rothausDefect on [ξ₁, 0]
    have hξ₁_neg : ξ₁ < 0 := hξ₁_mem.2
    have hcont' : ContinuousOn (deriv rothausDefect) (Icc ξ₁ 0) := by
      intro x hx
      have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1, hξ₁_mem.1, hx.1], by linarith [hx.2]⟩
      exact (differentiableAt_deriv_rothausDefect hx_mem).continuousAt.continuousWithinAt
    have hdiff' : DifferentiableOn ℝ (deriv rothausDefect) (Ioo ξ₁ 0) := by
      intro x hx
      have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1, hξ₁_mem.1, hx.1], by linarith [hx.2]⟩
      exact (differentiableAt_deriv_rothausDefect hx_mem).differentiableWithinAt
    obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_deriv_eq_slope (deriv rothausDefect) hξ₁_neg hcont' hdiff'
    simp only [deriv_rothausDefect_zero] at hξ₂_eq
    -- deriv rothausDefect(0) - deriv rothausDefect(ξ₁) = deriv² rothausDefect(ξ₂) * (0 - ξ₁)
    -- So deriv rothausDefect(ξ₁) = -deriv² rothausDefect(ξ₂) * (-ξ₁) = deriv² rothausDefect(ξ₂) * ξ₁
    have hξ₂_in : ξ₂ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1, hξ₁_mem.1, hξ₂_mem.1], by linarith [hξ₂_mem.2]⟩
    have h_deriv_ξ₁ : deriv rothausDefect ξ₁ = deriv (deriv rothausDefect) ξ₂ * ξ₁ := by
      -- hξ₂_eq : deriv (deriv rothausDefect) ξ₂ = (0 - deriv rothausDefect ξ₁) / (0 - ξ₁)
      have hξ₁_ne : ξ₁ ≠ 0 := ne_of_lt hξ₁_neg
      have h1 : deriv (deriv rothausDefect) ξ₂ * (0 - ξ₁) = 0 - deriv rothausDefect ξ₁ := by
        rw [hξ₂_eq, div_mul_cancel₀]
        exact sub_ne_zero.mpr hξ₁_ne.symm
      simp only [zero_sub] at h1
      linarith
    -- Now combine: rothausDefect(t) = deriv rothausDefect(ξ₁) * t / t = -deriv rothausDefect(ξ₁) * (-t) / (-t)
    have h_rothausDefect_t : rothausDefect t = deriv (deriv rothausDefect) ξ₂ * ξ₁ * t := by
      -- hξ₁_eq : deriv rothausDefect ξ₁ = (0 - rothausDefect t) / (0 - t)
      have ht_ne : t ≠ 0 := ne_of_lt ht_neg
      have h1 : deriv rothausDefect ξ₁ * (0 - t) = 0 - rothausDefect t := by
        rw [hξ₁_eq, div_mul_cancel₀]
        exact sub_ne_zero.mpr ht_ne.symm
      simp only [zero_sub] at h1
      rw [h_deriv_ξ₁] at h1
      linarith
    rw [h_rothausDefect_t]
    -- deriv² rothausDefect(ξ₂) ≥ 0, ξ₁ < 0, t < 0
    -- So deriv² rothausDefect(ξ₂) * ξ₁ ≤ 0
    -- And deriv² rothausDefect(ξ₂) * ξ₁ * t ≥ 0
    have h_d2_nonneg : 0 ≤ deriv (deriv rothausDefect) ξ₂ := deriv2_rothausDefect_nonneg hξ₂_in
    have h_ξ₁_neg' : ξ₁ < 0 := hξ₁_mem.2
    have h_t_neg : t < 0 := ht_neg
    have h_mid : deriv (deriv rothausDefect) ξ₂ * ξ₁ ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h_d2_nonneg (le_of_lt h_ξ₁_neg')
    exact mul_nonneg_of_nonpos_of_nonpos h_mid (le_of_lt h_t_neg)
  · exact absurd ht_zero ht0
  · -- Case t > 0: use MVT on [0, t]
    have hcont : ContinuousOn rothausDefect (Icc 0 t) := by
      intro x hx
      have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [ht.2, hx.2]⟩
      exact (differentiableAt_rothausDefect hx_mem).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ rothausDefect (Ioo 0 t) := by
      intro x hx
      have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [ht.2, hx.2]⟩
      exact (differentiableAt_rothausDefect hx_mem).differentiableWithinAt
    obtain ⟨ξ₁, hξ₁_mem, hξ₁_eq⟩ := exists_deriv_eq_slope rothausDefect ht_pos hcont hdiff
    simp only [rothausDefect_zero] at hξ₁_eq
    -- Now apply MVT again to deriv rothausDefect on [0, ξ₁]
    have hξ₁_pos : 0 < ξ₁ := hξ₁_mem.1
    have hcont' : ContinuousOn (deriv rothausDefect) (Icc 0 ξ₁) := by
      intro x hx
      have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [ht.2, hξ₁_mem.2, hx.2]⟩
      exact (differentiableAt_deriv_rothausDefect hx_mem).continuousAt.continuousWithinAt
    have hdiff' : DifferentiableOn ℝ (deriv rothausDefect) (Ioo 0 ξ₁) := by
      intro x hx
      have hx_mem : x ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [ht.2, hξ₁_mem.2, hx.2]⟩
      exact (differentiableAt_deriv_rothausDefect hx_mem).differentiableWithinAt
    obtain ⟨ξ₂, hξ₂_mem, hξ₂_eq⟩ := exists_deriv_eq_slope (deriv rothausDefect) hξ₁_pos hcont' hdiff'
    simp only [deriv_rothausDefect_zero] at hξ₂_eq
    have hξ₂_in : ξ₂ ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hξ₂_mem.1], by linarith [ht.2, hξ₁_mem.2, hξ₂_mem.2]⟩
    have h_deriv_ξ₁ : deriv rothausDefect ξ₁ = deriv (deriv rothausDefect) ξ₂ * ξ₁ := by
      -- hξ₂_eq : deriv (deriv rothausDefect) ξ₂ = (deriv rothausDefect ξ₁ - 0) / (ξ₁ - 0)
      have hξ₁_ne : ξ₁ ≠ 0 := ne_of_gt hξ₁_pos
      have h1 : deriv (deriv rothausDefect) ξ₂ * (ξ₁ - 0) = deriv rothausDefect ξ₁ - 0 := by
        rw [hξ₂_eq, div_mul_cancel₀]
        exact sub_ne_zero.mpr hξ₁_ne
      simp only [sub_zero] at h1
      linarith
    have h_rothausDefect_t : rothausDefect t = deriv (deriv rothausDefect) ξ₂ * ξ₁ * t := by
      -- hξ₁_eq : deriv rothausDefect ξ₁ = (rothausDefect t - 0) / (t - 0)
      have ht_ne : t ≠ 0 := ne_of_gt ht_pos
      have h1 : deriv rothausDefect ξ₁ * (t - 0) = rothausDefect t - 0 := by
        rw [hξ₁_eq, div_mul_cancel₀]
        exact sub_ne_zero.mpr ht_ne
      simp only [sub_zero] at h1
      rw [h_deriv_ξ₁] at h1
      linarith
    rw [h_rothausDefect_t]
    have h_d2_nonneg : 0 ≤ deriv (deriv rothausDefect) ξ₂ := deriv2_rothausDefect_nonneg hξ₂_in
    have h_ξ₁_pos' : 0 < ξ₁ := hξ₁_mem.1
    have h_t_pos : 0 < t := ht_pos
    exact mul_nonneg (mul_nonneg h_d2_nonneg (le_of_lt h_ξ₁_pos')) (le_of_lt h_t_pos)

/-- The Rothaus bound for positive weights `a` and `b`. The midpoint Jensen gap for
`x ↦ x * log x` is at most half the squared difference of their square roots. -/
theorem rothaus_lemma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a * log a + b * log b) / 2 - (a + b) / 2 * log ((a + b) / 2) ≤
    (sqrt a - sqrt b)^2 / 2 := by
  -- Define key quantities
  set m := (a + b) / 2 with hm_def
  set t := (a - b) / (a + b) with ht_def
  -- Basic inequalities
  have hab_pos : 0 < a + b := by linarith
  have hm_pos : 0 < m := by rw [hm_def]; linarith
  have hab_ne : a + b ≠ 0 := hab_pos.ne'
  -- Bounds on t
  have ht_upper : t < 1 := by
    rw [ht_def, div_lt_one hab_pos]
    linarith
  have ht_lower : -1 < t := by
    rw [ht_def, lt_div_iff₀ hab_pos]
    linarith
  have ht_mem : t ∈ Ioo (-1 : ℝ) 1 := ⟨ht_lower, ht_upper⟩
  -- Express a, b in terms of m, t
  have ha_eq : a = m * (1 + t) := by
    rw [hm_def, ht_def]
    field_simp
    ring
  have hb_eq : b = m * (1 - t) := by
    rw [hm_def, ht_def]
    field_simp
    ring
  have h1pt_pos : 0 < 1 + t := by linarith [ht_lower]
  have h1mt_pos : 0 < 1 - t := by linarith [ht_upper]
  -- The LHS equals m * phi(t) / 2
  have hLHS : (a * log a + b * log b) / 2 - (a + b) / 2 * log ((a + b) / 2) =
      m * phi t / 2 := by
    rw [ha_eq, hb_eq]
    simp only [phi, gPlus, gMinus]
    have hlog_a : log (m * (1 + t)) = log m + log (1 + t) := by
      rw [log_mul hm_pos.ne' h1pt_pos.ne']
    have hlog_b : log (m * (1 - t)) = log m + log (1 - t) := by
      rw [log_mul hm_pos.ne' h1mt_pos.ne']
    rw [hlog_a, hlog_b]
    have hsum : m * (1 + t) + m * (1 - t) = 2 * m := by ring
    rw [hsum]
    have hmid : (2 * m) / 2 = m := by ring
    rw [hmid]
    ring
  -- The RHS equals m * sqrtTerm(t) / 2
  have hRHS : (sqrt a - sqrt b)^2 / 2 = m * sqrtTerm t / 2 := by
    rw [ha_eq, hb_eq]
    have hsqrt_a : sqrt (m * (1 + t)) = sqrt m * sqrt (1 + t) :=
      sqrt_mul hm_pos.le (1 + t)
    have hsqrt_b : sqrt (m * (1 - t)) = sqrt m * sqrt (1 - t) :=
      sqrt_mul hm_pos.le (1 - t)
    rw [hsqrt_a, hsqrt_b]
    have hsqrt_factor : (sqrt m * sqrt (1 + t) - sqrt m * sqrt (1 - t))^2 =
        m * (sqrt (1 + t) - sqrt (1 - t))^2 := by
      have hsq : sqrt m * sqrt m = m := Real.mul_self_sqrt hm_pos.le
      calc (sqrt m * sqrt (1 + t) - sqrt m * sqrt (1 - t))^2
          = (sqrt m * (sqrt (1 + t) - sqrt (1 - t)))^2 := by ring
        _ = sqrt m * sqrt m * (sqrt (1 + t) - sqrt (1 - t))^2 := by ring
        _ = m * (sqrt (1 + t) - sqrt (1 - t))^2 := by rw [hsq]
    rw [hsqrt_factor]
    -- Now show (sqrt (1 + t) - sqrt (1 - t))^2 = sqrtTerm t
    have hst : (sqrt (1 + t) - sqrt (1 - t))^2 = sqrtTerm t := by
      rw [sqrt_diff_sq_eq ht_mem, sqrtTerm]
    rw [hst]
  -- Now we need: m * phi(t) / 2 ≤ m * sqrtTerm(t) / 2
  rw [hLHS, hRHS]
  -- Since m > 0, this is equivalent to phi(t) ≤ sqrtTerm(t)
  have h := rothausDefect_nonneg ht_mem
  -- rothausDefect(t) = sqrtTerm(t) - phi(t) ≥ 0, so phi(t) ≤ sqrtTerm(t)
  unfold rothausDefect at h
  have h_ineq : phi t ≤ 2 - 2 * sqrt (1 - t^2) := by linarith
  -- 2 - 2 * sqrt (1 - t^2) = sqrtTerm t
  have h_eq : 2 - 2 * sqrt (1 - t^2) = sqrtTerm t := by simp [sqrtTerm]
  rw [h_eq] at h_ineq
  calc m * phi t / 2
      ≤ m * sqrtTerm t / 2 := by nlinarith [hm_pos, h_ineq]

/-- For nonnegative weights `a` and `b`, the midpoint Jensen gap for `x ↦ x * log x`
is at most half the squared difference of their square roots. -/
theorem two_point_entropy_le_sq_sqrt_sub_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a * log a + b * log b) / 2 - (a + b) / 2 * log ((a + b) / 2) ≤
    (sqrt a - sqrt b)^2 / 2 := by
  have endpoint {x : ℝ} (hx : 0 < x) :
      x * log x / 2 - x / 2 * log (x / 2) ≤ sqrt x ^ 2 / 2 := by
    have hlog : log (2 : ℝ) ≤ 1 := by
      exact (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)).trans_eq (by norm_num)
    rw [Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.sq_sqrt hx.le]
    calc
      x * log x / 2 - x / 2 * (log x - log 2) = x / 2 * log 2 := by ring
      _ ≤ x / 2 * 1 := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = x / 2 := mul_one _
  rcases lt_or_eq_of_le ha with ha_pos | rfl
  · rcases lt_or_eq_of_le hb with hb_pos | rfl
    · exact rothaus_lemma ha_pos hb_pos
    · simpa only [zero_mul, add_zero, Real.sqrt_zero, sub_zero] using endpoint ha_pos
  · rcases lt_or_eq_of_le hb with hb_pos | rfl
    · simpa only [zero_mul, zero_add, Real.sqrt_zero, zero_sub, neg_sq] using endpoint hb_pos
    · simp

/-!
## Midpoint entropy and binary divergence

The midpoint gap is a scaled binary divergence when the sum of the two weights is positive.
-/

/-- φ(x) = x log x is convex on [0, ∞), so φ((a+b)/2) ≤ (φ(a) + φ(b))/2 -/
private theorem phi_convex_avg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) / 2 * log ((a + b) / 2) ≤ (a * log a + b * log b) / 2 := by
  by_cases hab : a + b = 0
  · -- If a + b = 0, then a = b = 0
    have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · -- Otherwise, use convexity of x log x
    have hconv := Real.convexOn_mul_log
    have ha_mem : a ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr ha
    have hb_mem : b ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr hb
    have h12 : (0 : ℝ) ≤ 1/2 := by norm_num
    have h12' : (1/2 : ℝ) + 1/2 = 1 := by norm_num
    have hkey := hconv.2 ha_mem hb_mem h12 h12 h12'
    simp only [smul_eq_mul] at hkey
    have hmid_eq : (1/2 : ℝ) * a + (1/2) * b = (a + b) / 2 := by ring
    rw [hmid_eq] at hkey
    calc (a + b) / 2 * log ((a + b) / 2)
        ≤ (1/2) * (a * log a) + (1/2) * (b * log b) := hkey
      _ = (a * log a + b * log b) / 2 := by ring

/-- The midpoint Jensen gap for `x ↦ x * log x`, given by the average of the two
function values minus the function value at their midpoint. -/
def twoPointEnt (a b : ℝ) : ℝ :=
  (a * log a + b * log b) / 2 - (a + b) / 2 * log ((a + b) / 2)

/-- Two-point entropy is nonnegative for nonnegative inputs (Jensen) -/
theorem twoPointEnt_nonneg (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ twoPointEnt a b := by
  unfold twoPointEnt
  have := phi_convex_avg a b ha hb
  linarith

/-- Two-point entropy at equal arguments is zero -/
@[simp] theorem twoPointEnt_self (a : ℝ) : twoPointEnt a a = 0 := by
  unfold twoPointEnt
  have h1 : (a + a) / 2 = a := by ring
  have h2 : (a * log a + a * log a) / 2 = a * log a := by ring
  simp only [h1, h2, sub_self]

/-- Two-point entropy is symmetric -/
theorem twoPointEnt_comm (a b : ℝ) : twoPointEnt a b = twoPointEnt b a := by
  unfold twoPointEnt
  have h1 : a + b = b + a := by ring
  have h2 : a * log a + b * log b = b * log b + a * log a := by ring
  simp only [h1, h2]

/-- For `p ∈ [0, 1]`, `log 2 - Real.binEntropy p` is the Kullback–Leibler divergence
from the binary law `(p, 1 - p)` to the uniform binary law. -/
def binaryKLfromUniform (p : ℝ) : ℝ := Real.log 2 - Real.binEntropy p

/-- binaryKLfromUniform is convex on [0, 1] since binEntropy is concave. -/
theorem binaryKLfromUniform_convexOn :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) binaryKLfromUniform := by
  have hconc := Real.strictConcave_binEntropy.concaveOn
  -- -binEntropy is convex, so log 2 - binEntropy is also convex
  have h1 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun p => -Real.binEntropy p) := hconc.neg
  have h2 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun _ => Real.log 2) :=
    convexOn_const _ (convex_Icc (0 : ℝ) 1)
  have h3 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun p => Real.log 2 + (-Real.binEntropy p)) :=
    h2.add h1
  convert h3 using 1
  ext p
  unfold binaryKLfromUniform
  ring

/-- The midpoint inequality for binaryKLfromUniform -/
theorem binaryKLfromUniform_midpoint_le {p₀ p₁ : ℝ}
    (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1) :
    binaryKLfromUniform ((p₀ + p₁) / 2) ≤
    (binaryKLfromUniform p₀ + binaryKLfromUniform p₁) / 2 := by
  have hconv := binaryKLfromUniform_convexOn
  have h12 : (0 : ℝ) ≤ 1/2 := by norm_num
  have h12' : (1/2 : ℝ) + 1/2 = 1 := by norm_num
  have hmid_eq : (1/2 : ℝ) * p₀ + 1/2 * p₁ = (p₀ + p₁) / 2 := by ring
  have hkey := hconv.2 hp₀ hp₁ h12 h12 h12'
  simp only [smul_eq_mul, hmid_eq] at hkey
  calc binaryKLfromUniform ((p₀ + p₁) / 2)
      ≤ (1/2) * binaryKLfromUniform p₀ + (1/2) * binaryKLfromUniform p₁ := hkey
    _ = (binaryKLfromUniform p₀ + binaryKLfromUniform p₁) / 2 := by ring

/-- Weighted convexity of binaryKLfromUniform: D(w₀p₀ + w₁p₁) ≤ w₀D(p₀) + w₁D(p₁) -/
private theorem binaryKLfromUniform_weighted_le {p₀ p₁ w₀ w₁ : ℝ}
    (hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1) (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) 1)
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw_sum : w₀ + w₁ = 1) :
    binaryKLfromUniform (w₀ * p₀ + w₁ * p₁) ≤
    w₀ * binaryKLfromUniform p₀ + w₁ * binaryKLfromUniform p₁ := by
  have hconv := binaryKLfromUniform_convexOn
  have hkey := hconv.2 hp₀ hp₁ hw₀ hw₁ hw_sum
  simp only [smul_eq_mul] at hkey
  exact hkey

/-- For nonnegative `x` and `y` with positive sum, the midpoint gap equals the
binary divergence at `x / (x + y)` scaled by the mean of `x` and `y`. -/
theorem twoPointEnt_eq_scaled_binaryKL {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : 0 < x + y) :
    twoPointEnt x y = ((x + y) / 2) * binaryKLfromUniform (x / (x + y)) := by
  have hxy_ne : x + y ≠ 0 := ne_of_gt hxy
  -- Expand and simplify
  by_cases hx_zero : x = 0
  · -- Case x = 0: twoPointEnt(0, y) = (y/2) * binaryKL(0) = (y/2) * log 2
    subst hx_zero
    simp only [zero_add] at hxy_ne hxy ⊢
    simp only [binaryKLfromUniform, zero_div, Real.binEntropy_zero, sub_zero]
    simp only [twoPointEnt, zero_mul, Real.log_zero, zero_add]
    -- Need: y * log y / 2 - (y/2) * log(y/2) = (y/2) * log 2
    have hy_pos : 0 < y := hxy
    have hlog_half : Real.log (y / 2) = Real.log y - Real.log 2 := by
      rw [Real.log_div (ne_of_gt hy_pos) (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hlog_half]
    ring
  by_cases hy_zero : y = 0
  · -- Case y = 0: twoPointEnt(x, 0) = (x/2) * binaryKL(1) = (x/2) * log 2
    subst hy_zero
    simp only [add_zero] at hxy_ne hxy ⊢
    simp only [binaryKLfromUniform, div_self hxy_ne, Real.binEntropy_one, sub_zero]
    simp only [twoPointEnt, mul_zero, Real.log_zero, add_zero]
    -- Need: x * log x / 2 - (x/2) * log(x/2) = (x/2) * log 2
    have hx_pos : 0 < x := hxy
    have hlog_half : Real.log (x / 2) = Real.log x - Real.log 2 := by
      rw [Real.log_div (ne_of_gt hx_pos) (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hlog_half]
    ring
  -- General case: x > 0 and y > 0
  have hx_pos : 0 < x := hx.lt_of_ne' hx_zero
  have hy_pos : 0 < y := hy.lt_of_ne' hy_zero
  have hyd_eq : y / (x + y) = 1 - x / (x + y) := by field_simp; ring
  -- Expand using binEntropy definition
  simp only [binaryKLfromUniform, twoPointEnt]
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  rw [← hyd_eq]
  have hlog_half : Real.log ((x + y) / 2) = Real.log (x + y) - Real.log 2 := by
    rw [Real.log_div (ne_of_gt hxy) (by norm_num : (2 : ℝ) ≠ 0)]
  have hlog_x : Real.log (x / (x + y)) = Real.log x - Real.log (x + y) := by
    rw [Real.log_div (ne_of_gt hx_pos) hxy_ne]
  have hlog_y : Real.log (y / (x + y)) = Real.log y - Real.log (x + y) := by
    rw [Real.log_div (ne_of_gt hy_pos) hxy_ne]
  rw [hlog_half, hlog_x, hlog_y]
  field_simp
  ring

/-- Twice the midpoint gap of the coordinatewise average of two nonnegative
pairs is at most the sum of their midpoint gaps. -/
theorem twoPointEnt_joint_convex (x₀ x₁ y₀ y₁ : ℝ)
    (hx₀ : 0 ≤ x₀) (hx₁ : 0 ≤ x₁) (hy₀ : 0 ≤ y₀) (hy₁ : 0 ≤ y₁) :
    2 * twoPointEnt ((x₀ + x₁) / 2) ((y₀ + y₁) / 2) ≤ twoPointEnt x₀ y₀ + twoPointEnt x₁ y₁ := by

  set s₀ := x₀ + y₀ with hs₀
  set s₁ := x₁ + y₁ with hs₁
  set xbar := (x₀ + x₁) / 2 with hxbar
  set ybar := (y₀ + y₁) / 2 with hybar
  set sbar := xbar + ybar with hsbar

  have hsbar_eq : sbar = (s₀ + s₁) / 2 := by simp only [hsbar, hxbar, hybar, hs₀, hs₁]; ring

  -- Handle degenerate cases
  by_cases hs₀_zero : s₀ = 0
  · -- If s₀ = 0, then x₀ = y₀ = 0, so twoPointEnt(x₀, y₀) = 0
    have hx₀_zero : x₀ = 0 := by linarith
    have hy₀_zero : y₀ = 0 := by linarith
    rw [hx₀_zero, hy₀_zero]
    simp only [zero_add, twoPointEnt_self]
    -- Unfold xbar, ybar to get explicit expressions
    simp only [hxbar, hybar, hx₀_zero, hy₀_zero, zero_add]
    -- Now goal is: 2 * twoPointEnt (x₁/2) (y₁/2) ≤ twoPointEnt x₁ y₁
    by_cases hs₁_zero : s₁ = 0
    · have hx₁_zero : x₁ = 0 := by linarith
      have hy₁_zero : y₁ = 0 := by linarith
      simp [hx₁_zero, hy₁_zero, twoPointEnt_self]
    · -- s₁ > 0, so we can use the KL representation
      have hs₁_pos : 0 < s₁ := by
        rcases hx₁.lt_or_eq with h | h
        · linarith
        · -- h : 0 = x₁, so x₁ = 0
          have hx₁_eq : x₁ = 0 := h.symm
          -- s₁ = x₁ + y₁ = 0 + y₁ = y₁, but s₁ ≠ 0, so y₁ > 0
          simp only [hs₁, hx₁_eq, zero_add] at hs₁_zero
          linarith [hy₁.lt_of_ne' hs₁_zero]
      -- twoPointEnt(x₁/2, y₁/2) = (s₁/4) * D(p₁) and twoPointEnt(x₁, y₁) = (s₁/2) * D(p₁)
      have hsum_half_pos : 0 < x₁/2 + y₁/2 := by linarith
      rw [twoPointEnt_eq_scaled_binaryKL (by linarith : 0 ≤ x₁/2) (by linarith : 0 ≤ y₁/2) hsum_half_pos]
      rw [twoPointEnt_eq_scaled_binaryKL hx₁ hy₁ hs₁_pos]
      -- Goal: 2 * ((x₁/2 + y₁/2) / 2 * D(...)) ≤ (x₁ + y₁) / 2 * D(x₁/(x₁+y₁))
      -- Note: (x₁/2 + y₁/2) / 2 = (x₁ + y₁) / 4 and (x₁/2)/(x₁/2 + y₁/2) = x₁/(x₁+y₁)
      have hp₁_eq' : x₁ / 2 / (x₁ / 2 + y₁ / 2) = x₁ / (x₁ + y₁) := by field_simp
      rw [hp₁_eq']
      -- Now: 2 * ((x₁/2 + y₁/2) / 2 * D(x₁/(x₁+y₁))) ≤ (x₁+y₁) / 2 * D(x₁/(x₁+y₁))
      have hsimp : (x₁ / 2 + y₁ / 2) / 2 = (x₁ + y₁) / 4 := by ring
      rw [hsimp]
      -- Now: 2 * ((x₁+y₁)/4 * D(...)) ≤ (x₁+y₁)/2 * D(...)
      linarith

  by_cases hs₁_zero : s₁ = 0
  · -- If s₁ = 0, then x₁ = y₁ = 0, so twoPointEnt(x₁, y₁) = 0
    have hx₁_zero : x₁ = 0 := by linarith
    have hy₁_zero : y₁ = 0 := by linarith
    rw [hx₁_zero, hy₁_zero]
    simp only [add_zero, twoPointEnt_self]
    -- Unfold xbar, ybar to get explicit expressions
    simp only [hxbar, hybar, hx₁_zero, hy₁_zero, add_zero]
    -- Now goal is: 2 * twoPointEnt (x₀/2) (y₀/2) ≤ twoPointEnt x₀ y₀
    have hs₀_pos : 0 < s₀ := by
      rcases hx₀.lt_or_eq with h | h
      · linarith
      · -- h : 0 = x₀, so x₀ = 0
        have hx₀_eq : x₀ = 0 := h.symm
        simp only [hs₀, hx₀_eq, zero_add] at hs₀_zero
        linarith [hy₀.lt_of_ne' hs₀_zero]
    have hsum_half_pos₀ : 0 < x₀/2 + y₀/2 := by linarith
    rw [twoPointEnt_eq_scaled_binaryKL (by linarith : 0 ≤ x₀/2) (by linarith : 0 ≤ y₀/2) hsum_half_pos₀]
    rw [twoPointEnt_eq_scaled_binaryKL hx₀ hy₀ hs₀_pos]
    -- Similar simplification as the s₁ case
    have hp₀_eq' : x₀ / 2 / (x₀ / 2 + y₀ / 2) = x₀ / (x₀ + y₀) := by field_simp
    rw [hp₀_eq']
    have hsimp₀ : (x₀ / 2 + y₀ / 2) / 2 = (x₀ + y₀) / 4 := by ring
    rw [hsimp₀]
    linarith

  -- Main case: s₀ > 0 and s₁ > 0
  have hs₀_pos : 0 < s₀ := by
    rcases hx₀.lt_or_eq with h | h
    · linarith
    · have hx₀_eq : x₀ = 0 := h.symm
      simp only [hs₀, hx₀_eq, zero_add] at hs₀_zero
      linarith [hy₀.lt_of_ne' hs₀_zero]
  have hs₁_pos : 0 < s₁ := by
    rcases hx₁.lt_or_eq with h | h
    · linarith
    · have hx₁_eq : x₁ = 0 := h.symm
      simp only [hs₁, hx₁_eq, zero_add] at hs₁_zero
      linarith [hy₁.lt_of_ne' hs₁_zero]
  have hsbar_pos : 0 < sbar := by rw [hsbar_eq]; linarith

  -- Define the probabilities
  set p₀ := x₀ / s₀ with hp₀_def
  set p₁ := x₁ / s₁ with hp₁_def
  set pbar := xbar / sbar with hpbar_def

  -- p₀, p₁ ∈ [0, 1]
  have hp₀_mem : p₀ ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg hx₀ (le_of_lt hs₀_pos)
    · rw [div_le_one hs₀_pos]; linarith
  have hp₁_mem : p₁ ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg hx₁ (le_of_lt hs₁_pos)
    · rw [div_le_one hs₁_pos]; linarith

  -- Define the weights
  set w₀ := s₀ / (s₀ + s₁) with hw₀_def
  set w₁ := s₁ / (s₀ + s₁) with hw₁_def

  have hw₀_nonneg : 0 ≤ w₀ := div_nonneg (le_of_lt hs₀_pos) (by linarith)
  have hw₁_nonneg : 0 ≤ w₁ := div_nonneg (le_of_lt hs₁_pos) (by linarith)
  have hs_sum_ne : s₀ + s₁ ≠ 0 := by linarith
  have hw_sum : w₀ + w₁ = 1 := by
    simp only [hw₀_def, hw₁_def]
    rw [← add_div, div_self hs_sum_ne]

  -- Key: pbar is a weighted average of p₀ and p₁
  have hs₀_ne : s₀ ≠ 0 := ne_of_gt hs₀_pos
  have hs₁_ne : s₁ ≠ 0 := ne_of_gt hs₁_pos
  have hpbar_eq : pbar = w₀ * p₀ + w₁ * p₁ := by
    have hLHS : pbar = (x₀ + x₁) / (s₀ + s₁) := by
      simp only [hpbar_def, hxbar, hsbar_eq]
      field_simp [hs_sum_ne]
    have hw₀p₀ : w₀ * p₀ = x₀ / (s₀ + s₁) := by
      simp only [hw₀_def, hp₀_def]
      field_simp [hs₀_ne, hs_sum_ne]
    have hw₁p₁ : w₁ * p₁ = x₁ / (s₀ + s₁) := by
      simp only [hw₁_def, hp₁_def]
      field_simp [hs₁_ne, hs_sum_ne]
    rw [hLHS, hw₀p₀, hw₁p₁, ← add_div]

  -- Express twoPointEnts using binaryKLfromUniform
  have hxbar_nonneg : 0 ≤ xbar := by simp only [hxbar]; linarith
  have hybar_nonneg : 0 ≤ ybar := by simp only [hybar]; linarith

  rw [twoPointEnt_eq_scaled_binaryKL hxbar_nonneg hybar_nonneg hsbar_pos]
  rw [twoPointEnt_eq_scaled_binaryKL hx₀ hy₀ hs₀_pos]
  rw [twoPointEnt_eq_scaled_binaryKL hx₁ hy₁ hs₁_pos]

  -- Simplify sbar and pbar
  have hsbar_simp : sbar = (s₀ + s₁) / 2 := hsbar_eq
  have hpbar_simp : xbar / sbar = pbar := by
    simp only [hpbar_def, hxbar, hsbar_eq, hs₀, hs₁]

  -- First replace xbar + ybar with sbar, then apply simplifications
  simp only [← hsbar]
  rw [hpbar_simp, hsbar_simp]

  -- Now we have: 2 * ((s₀+s₁)/2 / 2) * D(pbar) ≤ (s₀/2) * D(p₀) + (s₁/2) * D(p₁)
  -- Which simplifies to: ((s₀+s₁)/2) * D(pbar) ≤ (s₀/2) * D(p₀) + (s₁/2) * D(p₁)

  have hLHS_simp : 2 * ((s₀ + s₁) / 2 / 2 * binaryKLfromUniform pbar) =
                   ((s₀ + s₁) / 2) * binaryKLfromUniform pbar := by ring
  rw [hLHS_simp]

  -- Apply convexity: D(pbar) ≤ w₀ * D(p₀) + w₁ * D(p₁)
  have hconv := binaryKLfromUniform_weighted_le hp₀_mem hp₁_mem hw₀_nonneg hw₁_nonneg hw_sum
  rw [← hpbar_eq] at hconv

  -- Multiply by ((s₀ + s₁) / 2)
  have hscale : ((s₀ + s₁) / 2) * binaryKLfromUniform pbar ≤
                ((s₀ + s₁) / 2) * (w₀ * binaryKLfromUniform p₀ + w₁ * binaryKLfromUniform p₁) := by
    apply mul_le_mul_of_nonneg_left hconv
    linarith

  calc ((s₀ + s₁) / 2) * binaryKLfromUniform pbar
      ≤ ((s₀ + s₁) / 2) * (w₀ * binaryKLfromUniform p₀ + w₁ * binaryKLfromUniform p₁) := hscale
    _ = ((s₀ + s₁) / 2) * w₀ * binaryKLfromUniform p₀ +
        ((s₀ + s₁) / 2) * w₁ * binaryKLfromUniform p₁ := by ring
    _ = (s₀ / 2) * binaryKLfromUniform p₀ + (s₁ / 2) * binaryKLfromUniform p₁ := by
        simp only [hw₀_def, hw₁_def]; field_simp

/-- The two-point entropy of the coordinatewise midpoint of two nonnegative pairs
is at most the average of their two-point entropies. -/
theorem twoPointEnt_midpoint_convex (a₀ a₁ b₀ b₁ : ℝ)
    (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁) (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) :
    twoPointEnt ((a₀ + a₁) / 2) ((b₀ + b₁) / 2) ≤
    (twoPointEnt a₀ b₀ + twoPointEnt a₁ b₁) / 2 := by
  have h := twoPointEnt_joint_convex a₀ a₁ b₀ b₁ ha₀ ha₁ hb₀ hb₁
  linarith

end LogSobolev

end

