/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Convergence.GeometricRate
import ReasLib.Analysis.Convergence.QuadraticRecurrence
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Order.Filter.Extr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local radius recurrence for gradient descent

Below the radius threshold `2 μ / M`, the maximum of the two affine
step factors is minimized at `2 / (L + μ)`. Using this choice in the
one-step radius estimate gives a quadratic scalar recurrence and
keeps all subsequent radii below the threshold. The ratio of the radius
to the remaining gap contracts geometrically, yielding explicit bounds
on the radius and its reciprocal gap.

## References

* Yurii Nesterov, *Introductory Lectures on Convex Optimization: A Basic Course* (2004), Chapter 1.
-/

@[expose] public section

noncomputable section

namespace GradientDescent.LocalRadius

/-- The local radius threshold is `2 * μ / M`, where the unit `M : NNRealˣ` is positive. -/
def radius (μ : ℝ) (M : NNRealˣ) : ℝ :=
  2 * μ / (M : ℝ)

/-- The radius threshold unfolds to `2 * μ / M`. -/
theorem radius_def (μ : ℝ) (M : NNRealˣ) :
    radius μ M = 2 * μ / (M : ℝ) :=
  rfl

/-- The maximum of the two affine radius factors at radius `x` and step size `t`. -/
def stepFactor (μ L : ℝ) (M : NNRealˣ) (x t : ℝ) : ℝ :=
  max (1 - t * (μ - (M : ℝ) * x / 2)) (t * (L + (M : ℝ) * x / 2) - 1)

/-- The radius `x` scaled by `M / (L + μ)`. -/
def scaledRadius (μ L : ℝ) (M : NNRealˣ) (x : ℝ) : ℝ :=
  ((M : ℝ) / (L + μ)) * x

/-- The ratio of `x` to its distance below the radius threshold. -/
def gapRatio (μ : ℝ) (M : NNRealˣ) (x : ℝ) : ℝ :=
  x / (radius μ M - x)

variable {r h : ℕ → ℝ} {μ L : ℝ} {M : NNRealˣ}

/-- When `L + μ > 0`, the two affine factors coincide exactly at the step `2 / (L + μ)`. -/
private lemma affineFactors_eq_iff
    (hLμ : 0 < L + μ) {k : ℕ} {hStep : ℝ} :
    1 - hStep * (μ - (M : ℝ) * r k / 2) = hStep * (L + (M : ℝ) * r k / 2) - 1 ↔
      hStep = 2 / (L + μ) := by
  constructor
  · intro heq
    apply (eq_div_iff hLμ.ne').2
    linarith
  · rintro rfl
    field_simp [hLμ.ne']
    ring

/-- At the step `2 / (L + μ)`, the affine maximum is `((L - μ) + M * r k) / (L + μ)`
when `L + μ > 0`. -/
lemma stepFactor_at_optimalStep
    (hLμ : 0 < L + μ) (k : ℕ) :
    stepFactor μ L M (r k) (2 / (L + μ)) = ((L - μ) + (M : ℝ) * r k) / (L + μ) := by
  let t : ℝ := 2 / (L + μ)
  have hcross : 1 - t * (μ - (M : ℝ) * r k / 2) = t * (L + (M : ℝ) * r k / 2) - 1 :=
    (affineFactors_eq_iff (r := r) (M := M) (k := k) hLμ).2 rfl
  change stepFactor μ L M (r k) t = _
  rw [stepFactor, max_eq_left hcross.ge]
  dsimp [t]
  field_simp [hLμ.ne']
  ring

/-- If `0 < μ ≤ L` and `0 ≤ r k < radius μ M`, any minimizer of the step factor over
positive steps equals `2 / (L + μ)`. -/
theorem optimalStep_eq
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {k : ℕ} {hStar : ℝ}
    (hrk_nonneg : 0 ≤ r k) (hrk_lt : r k < radius μ M)
    (hopt : IsMinOn (stepFactor μ L M (r k)) (Set.Ioi (0 : ℝ)) hStar) :
    hStar = (2 / (L + μ)) := by
  have hLμ : 0 < L + μ := by linarith
  have hM : 0 < (M : ℝ) := by
    exact_mod_cast (show 0 < (M : NNReal) from pos_iff_ne_zero.mpr (Units.ne_zero M))
  let t : ℝ := 2 / (L + μ)
  let a : ℝ := μ - (M : ℝ) * r k / 2
  let b : ℝ := L + (M : ℝ) * r k / 2
  have ha : 0 < a := by
    have hmul : r k * (M : ℝ) < 2 * μ := (lt_div_iff₀ hM).mp hrk_lt
    dsimp [a]
    linarith
  have hb : 0 < b := by
    dsimp [b]
    linarith [mul_nonneg hM.le hrk_nonneg]
  have ht : t ∈ Set.Ioi (0 : ℝ) := div_pos (by norm_num) hLμ
  have hcross : 1 - t * a = t * b - 1 :=
    (affineFactors_eq_iff (r := r) (M := M) (k := k) hLμ).2 rfl
  have hmin := (isMinOn_iff.mp hopt) t ht
  change max (1 - hStar * a) (hStar * b - 1) ≤ max (1 - t * a) (t * b - 1) at hmin
  change hStar = t
  rcases lt_trichotomy hStar t with hlt | heq | hgt
  · rw [max_eq_left hcross.ge] at hmin
    have hleft := le_trans (le_max_left (1 - hStar * a) (hStar * b - 1)) hmin
    linarith [mul_pos (sub_pos.mpr hlt) ha]
  · exact heq
  · rw [max_eq_right hcross.le] at hmin
    have hright := le_trans (le_max_right (1 - hStar * a) (hStar * b - 1)) hmin
    linarith [mul_pos (sub_pos.mpr hgt) hb]

/-- If `0 < μ ≤ L` and `r k` is below the radius threshold, its scaled value is below
`2 * μ / (L + μ)`. -/
private lemma scaledRadius_lt
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {k : ℕ} (hrk_lt : r k < radius μ M) :
    scaledRadius μ L M (r k) < (2 * μ / (L + μ)) := by
  have hLμ : 0 < L + μ := by
    nlinarith [hμ, hμL]
  have hM : 0 < (M : ℝ) := by
    exact_mod_cast (show 0 < (M : NNReal) from by
      exact pos_iff_ne_zero.mpr (Units.ne_zero M))
  have hMr_lt : (M : ℝ) * r k < 2 * μ := by
    unfold radius at hrk_lt
    have hmul : r k * (M : ℝ) < 2 * μ := by
      exact (lt_div_iff₀ hM).mp hrk_lt
    simpa [mul_comm] using hmul
  calc
    scaledRadius μ L M (r k) = ((M : ℝ) * r k) / (L + μ) := by
      unfold scaledRadius
      ring
    _ < (2 * μ / (L + μ)) := by
      exact (div_lt_div_iff_of_pos_right hLμ).2 hMr_lt

/-- For `0 < μ ≤ L` and a radius below the threshold, the gap ratio is also
`a / (q - a)`, where `a` is the scaled radius and `q = 2 * μ / (L + μ)`. -/
private lemma gapRatio_eq_scaled_div_sub
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {k : ℕ} (hrk_lt : r k < radius μ M) :
    gapRatio μ M (r k) = scaledRadius μ L M (r k) / ((2 * μ / (L + μ)) - scaledRadius μ L M (r k)) := by
  have hLμ : 0 < L + μ := by
    nlinarith
  have hM : 0 < (M : ℝ) := by
    exact_mod_cast (show 0 < (M : NNReal) from by
      exact pos_iff_ne_zero.mpr (Units.ne_zero M))
  have hM_ne : (M : ℝ) ≠ 0 := by
    exact_mod_cast (show (M : NNReal) ≠ 0 from by
      exact Units.ne_zero M)
  have hMr_lt : (M : ℝ) * r k < 2 * μ := by
    unfold radius at hrk_lt
    have hmul : r k * (M : ℝ) < 2 * μ := by
      exact (lt_div_iff₀ hM).mp hrk_lt
    simpa [mul_comm] using hmul
  have hshared_pos : 0 < 2 * μ - (M : ℝ) * r k := by
    nlinarith
  have hradius_sub :
      radius μ M - r k = (2 * μ - (M : ℝ) * r k) / (M : ℝ) := by
    unfold radius
    field_simp [hM_ne]
  have hq_sub :
      (2 * μ / (L + μ)) - scaledRadius μ L M (r k) = (2 * μ - (M : ℝ) * r k) / (L + μ) := by
    unfold scaledRadius
    field_simp [hLμ.ne']
  unfold gapRatio
  rw [hradius_sub, hq_sub]
  unfold scaledRadius
  field_simp [hM_ne, hLμ.ne', hshared_pos.ne']

/-- For `0 < μ ≤ L` and a radius below the threshold, the scaled radius is
`q * g / (1 + g)`, where `g` is the gap ratio and `q = 2 * μ / (L + μ)`. -/
private lemma scaledRadius_eq_gapRatio_div
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {k : ℕ} (hrk_lt : r k < radius μ M) :
    scaledRadius μ L M (r k) = (2 * μ / (L + μ)) * gapRatio μ M (r k) / (1 + gapRatio μ M (r k)) := by
  have hLμ : 0 < L + μ := by
    nlinarith [hμ, hμL]
  have hq_pos : 0 < (2 * μ / (L + μ)) := by
    positivity
  have hq_ne : (2 * μ / (L + μ)) ≠ 0 := hq_pos.ne'
  have hscaled_lt_q :=
    scaledRadius_lt (r := r) (μ := μ) (L := L) (M := M) hμ hμL hrk_lt
  let a : ℝ := scaledRadius μ L M (r k)
  have ha_lt : a < (2 * μ / (L + μ)) := by
    simpa [a] using hscaled_lt_q
  have hqa_ne : (2 * μ / (L + μ)) - a ≠ 0 := sub_ne_zero.mpr ha_lt.ne.symm
  have hsum :
      1 + a / ((2 * μ / (L + μ)) - a) = (2 * μ / (L + μ)) / ((2 * μ / (L + μ)) - a) := by
    calc
      1 + a / ((2 * μ / (L + μ)) - a) = ((2 * μ / (L + μ)) - a) / ((2 * μ / (L + μ)) - a) + a / ((2 * μ / (L + μ)) - a) := by
        rw [div_self hqa_ne]
      _ = (((2 * μ / (L + μ)) - a) + a) / ((2 * μ / (L + μ)) - a) := by
        rw [← add_div]
      _ = (2 * μ / (L + μ)) / ((2 * μ / (L + μ)) - a) := by
        ring
  have hq_gap :
      (2 * μ / (L + μ)) * (a / ((2 * μ / (L + μ)) - a)) / (1 + a / ((2 * μ / (L + μ)) - a)) = a := by
    rw [hsum]
    have hq_div_ne : (2 * μ / (L + μ)) / ((2 * μ / (L + μ)) - a) ≠ 0 := div_ne_zero hq_ne hqa_ne
    apply (div_eq_iff hq_div_ne).2
    field_simp [hq_ne, hqa_ne]
  rw [gapRatio_eq_scaled_div_sub
    (r := r) (μ := μ) (L := L) (M := M) hμ hμL hrk_lt]
  simpa [a] using hq_gap.symm

/-- For a positive radius below the threshold, the threshold divided by the radius minus one
is the reciprocal of the gap ratio. -/
private lemma reciprocal_gapRatio
    {k : ℕ} (hrk_pos : 0 < r k) (hrk_lt : r k < radius μ M) :
    radius μ M / r k - 1 = 1 / gapRatio μ M (r k) := by
  have hgap_den : radius μ M - r k ≠ 0 := sub_ne_zero.mpr hrk_lt.ne.symm
  unfold gapRatio
  field_simp [hgap_den, hrk_pos.ne']

/-- For `0 < μ ≤ L`, if every step equals `2 / (L + μ)`, the one-step radius estimate gives
the quadratic bound `((L - μ) * r k + M * (r k)^2) / (L + μ)` for `r (k+1)`. -/
theorem radius_recurrence_of_step_eq
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hstep : ∀ k : ℕ, h k = (2 / (L + μ)))
    (hrec : ∀ k : ℕ, r (k + 1) ≤ stepFactor μ L M (r k) (h k) * r k)
    (k : ℕ) :
    r (k + 1) ≤ ((L - μ) * r k + (M : ℝ) * r k ^ (2 : ℕ)) / (L + μ) := by
  have hLμ : 0 < L + μ := by
    nlinarith [hμ, hμL]
  calc
    r (k + 1) ≤ stepFactor μ L M (r k) (h k) * r k := hrec k
    _ = stepFactor μ L M (r k) (2 / (L + μ)) * r k := by rw [hstep k]
    _ = (((L - μ) + (M : ℝ) * r k) / (L + μ)) * r k := by
      rw [stepFactor_at_optimalStep (r := r) (μ := μ) (L := L) (M := M) hLμ k]
    _ = ((L - μ) * r k + (M : ℝ) * r k ^ (2 : ℕ)) / (L + μ) := by
      rw [mul_comm, ← mul_div_assoc]
      congr 1
      ring

/-- For `0 < μ ≤ L` and the constant step `2 / (L + μ)`, the one-step radius estimate gives
`a (k+1) ≤ (1 - q + a k) * a k` for the scaled radii `a` and `q = 2 * μ / (L + μ)`. -/
theorem scaledRadius_recurrence_of_step_eq
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hstep : ∀ k : ℕ, h k = (2 / (L + μ)))
    (hrec : ∀ k : ℕ, r (k + 1) ≤ stepFactor μ L M (r k) (h k) * r k)
    (k : ℕ) :
    scaledRadius μ L M (r (k + 1)) ≤ (1 - (2 * μ / (L + μ)) + scaledRadius μ L M (r k)) * scaledRadius μ L M (r k) := by
  have hLμ : 0 < L + μ := by
    nlinarith [hμ, hμL]
  have hM : 0 < (M : ℝ) := by
    exact_mod_cast (show 0 < (M : NNReal) from by
      exact pos_iff_ne_zero.mpr (Units.ne_zero M))
  have hscale_nonneg : 0 ≤ (M : ℝ) / (L + μ) := by
    positivity
  have hraw :=
    mul_le_mul_of_nonneg_left
      (radius_recurrence_of_step_eq
        (r := r) (h := h) (μ := μ) (L := L) (M := M) hμ hμL hstep hrec k)
      hscale_nonneg
  calc
    scaledRadius μ L M (r (k + 1)) = ((M : ℝ) / (L + μ)) * r (k + 1) := by
      rfl
    _ ≤ ((M : ℝ) / (L + μ)) *
        (((L - μ) * r k + (M : ℝ) * r k ^ (2 : ℕ)) / (L + μ)) := hraw
    _ = (1 - (2 * μ / (L + μ)) + scaledRadius μ L M (r k)) * scaledRadius μ L M (r k) := by
      unfold scaledRadius
      field_simp [hLμ.ne']
      ring

/-- For `0 < μ ≤ L`, a nonnegative radius sequence starting strictly between zero and the
threshold stays below the threshold under the one-step estimate and minimizing schedule.
Each minimizing step equals `2 / (L + μ)`. -/
theorem step_eq_and_radius_lt
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hr0 : 0 < r 0 ∧ r 0 < radius μ M)
    (hr_nonneg : ∀ k : ℕ, 0 ≤ r k)
    (hopt : ∀ k : ℕ, IsMinOn (stepFactor μ L M (r k)) (Set.Ioi (0 : ℝ)) (h k))
    (hrec : ∀ k : ℕ, r (k + 1) ≤ stepFactor μ L M (r k) (h k) * r k)
    (k : ℕ) :
    h k = (2 / (L + μ)) ∧ r k < radius μ M := by
  have hLμ : 0 < L + μ := by
    nlinarith [hμ, hμL]
  have hM : 0 < (M : ℝ) := by
    exact_mod_cast (show 0 < (M : NNReal) from by
      exact pos_iff_ne_zero.mpr (Units.ne_zero M))
  induction k with
  | zero =>
      constructor
      ·
        exact optimalStep_eq
          (r := r) (μ := μ) (L := L) (M := M) hμ hμL
          (hr_nonneg 0) hr0.2 (hopt 0)
      · exact hr0.2
  | succ k ih =>
      rcases ih with ⟨hk_eq, hrk_lt⟩
      have hMr_lt : (M : ℝ) * r k < 2 * μ := by
        unfold radius at hrk_lt
        have hmul : r k * (M : ℝ) < 2 * μ := by
          exact (lt_div_iff₀ hM).mp hrk_lt
        simpa [mul_comm] using hmul
      have hcoeff_lt_one : (((L - μ) + (M : ℝ) * r k) / (L + μ)) < 1 := by
        have hnumer_lt : (L - μ) + (M : ℝ) * r k < L + μ := by
          nlinarith
        have hnumer_lt' : (L - μ) + (M : ℝ) * r k < 1 * (L + μ) := by
          simpa using hnumer_lt
        exact (div_lt_iff₀ hLμ).2 hnumer_lt'
      have hr_succ_lt : r (k + 1) < radius μ M := by
        calc
          r (k + 1) ≤ (((L - μ) + (M : ℝ) * r k) / (L + μ)) * r k := by
            calc
              r (k + 1) ≤ stepFactor μ L M (r k) (h k) * r k := hrec k
              _ = stepFactor μ L M (r k) (2 / (L + μ)) * r k := by rw [hk_eq]
              _ = (((L - μ) + (M : ℝ) * r k) / (L + μ)) * r k := by
                rw [stepFactor_at_optimalStep (r := r) (μ := μ) (L := L) (M := M) hLμ k]
          _ ≤ r k := by
            have hrk_nonneg := hr_nonneg k
            have hcoeff_le_one : (((L - μ) + (M : ℝ) * r k) / (L + μ)) ≤ 1 := hcoeff_lt_one.le
            exact by
              simpa using mul_le_mul_of_nonneg_right hcoeff_le_one hrk_nonneg
          _ < radius μ M := hrk_lt
      constructor
      ·
        exact optimalStep_eq
          (r := r) (μ := μ) (L := L) (M := M) hμ hμL
          (hr_nonneg (k + 1)) hr_succ_lt (hopt (k + 1))
      · exact hr_succ_lt

/-- For `0 < μ ≤ L`, the one-step radius estimate with minimizing steps contracts the gap ratio
by a factor of `1 / (1 + 2 * μ / (L + μ))` along a nonnegative trajectory starting strictly
between zero and the threshold. -/
lemma gapRatio_step_bound
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hr0 : 0 < r 0 ∧ r 0 < radius μ M)
    (hr_nonneg : ∀ k : ℕ, 0 ≤ r k)
    (hopt : ∀ k : ℕ, IsMinOn (stepFactor μ L M (r k)) (Set.Ioi (0 : ℝ)) (h k))
    (hrec : ∀ k : ℕ, r (k + 1) ≤ stepFactor μ L M (r k) (h k) * r k)
    (k : ℕ) :
    gapRatio μ M (r (k + 1)) ≤ gapRatio μ M (r k) / (1 + (2 * μ / (L + μ))) := by
  let q : ℝ := 2 * μ / (L + μ)
  let a : ℝ := scaledRadius μ L M (r k)
  let b : ℝ := scaledRadius μ L M (r (k + 1))
  have hLμ : 0 < L + μ := by linarith
  have hM : 0 < (M : ℝ) := by
    exact_mod_cast (show 0 < (M : NNReal) from pos_iff_ne_zero.mpr (Units.ne_zero M))
  have hscale : 0 ≤ (M : ℝ) / (L + μ) := div_nonneg hM.le hLμ.le
  have ha : 0 ≤ a := mul_nonneg hscale (hr_nonneg k)
  have hb : 0 ≤ b := mul_nonneg hscale (hr_nonneg (k + 1))
  have hinvariant := step_eq_and_radius_lt hμ hμL hr0 hr_nonneg hopt hrec
  have haq : a < q := scaledRadius_lt hμ hμL (hinvariant k).2
  have hscaled : b ≤ (1 - q + a) * a :=
    scaledRadius_recurrence_of_step_eq hμ hμL (fun j ↦ (hinvariant j).1) hrec k
  rw [gapRatio_eq_scaled_div_sub (L := L) hμ hμL (hinvariant (k + 1)).2,
    gapRatio_eq_scaled_div_sub (L := L) hμ hμL (hinvariant k).2]
  change b / (q - b) ≤ (a / (q - a)) / (1 + q)
  exact Real.div_gap_le_of_quadratic_step (ha.trans haq.le) ha haq hb hscaled

/-- For `0 < μ ≤ L`, the one-step radius estimate with minimizing steps gives the gap ratio
a geometric rate with parameter `q / (1 + q)` and coefficient equal to the initial gap ratio,
where `q = 2 * μ / (L + μ)`. The nonnegative trajectory starts strictly between zero and
the radius threshold. -/
theorem gapRatio_hasGeometricRate
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hr0 : 0 < r 0 ∧ r 0 < radius μ M)
    (hr_nonneg : ∀ k : ℕ, 0 ≤ r k)
    (hopt : ∀ k : ℕ, IsMinOn (stepFactor μ L M (r k)) (Set.Ioi (0 : ℝ)) (h k))
    (hrec : ∀ k : ℕ, r (k + 1) ≤ stepFactor μ L M (r k) (h k) * r k)
    : HasGeometricRateOfConvergence (fun j ↦ gapRatio μ M (r j))
        ((2 * μ / (L + μ)) / (1 + 2 * μ / (L + μ))) (gapRatio μ M (r 0)) := by
  have hq_pos : 0 < (2 * μ / (L + μ)) := by
    have hLμ : 0 < L + μ := by
      nlinarith
    positivity
  have hrate_le_one : (2 * μ / (L + μ)) / (1 + (2 * μ / (L + μ))) ≤ 1 := by
    have honeq_pos : 0 < 1 + (2 * μ / (L + μ)) := by
      linarith
    exact (div_le_iff₀ honeq_pos).2 <| by
      nlinarith
  have hfactor : 1 - (2 * μ / (L + μ)) / (1 + (2 * μ / (L + μ))) = 1 / (1 + (2 * μ / (L + μ))) := by
    have honeq_pos : 0 < 1 + (2 * μ / (L + μ)) := by
      linarith
    field_simp [honeq_pos.ne']
    ring

  refine HasGeometricRateOfConvergence.of_step_bound hrate_le_one le_rfl ?_
  intro k
  calc
    gapRatio μ M (r (k + 1)) ≤ gapRatio μ M (r k) / (1 + (2 * μ / (L + μ))) := by
      exact gapRatio_step_bound
        (r := r) (h := h) (μ := μ) (L := L) (M := M)
        hμ hμL hr0 hr_nonneg hopt hrec k
    _ = (1 - (2 * μ / (L + μ)) / (1 + (2 * μ / (L + μ)))) * gapRatio μ M (r k) := by
      rw [hfactor]
      ring

/-- For `0 < μ ≤ L`, if all radii are positive, the initial radius is below the threshold, and
the one-step estimate holds with minimizing steps, the reciprocal gap is at least the initial
reciprocal gap multiplied by `(1 + 2 * μ / (L + μ))^k`. -/
theorem reciprocalGap_lower_bound
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hr0 : 0 < r 0 ∧ r 0 < radius μ M)
    (hr_nonneg : ∀ k : ℕ, 0 ≤ r k)
    (hopt : ∀ k : ℕ, IsMinOn (stepFactor μ L M (r k)) (Set.Ioi (0 : ℝ)) (h k))
    (hrec : ∀ k : ℕ, r (k + 1) ≤ stepFactor μ L M (r k) (h k) * r k)
    (hr_pos : ∀ k : ℕ, 0 < r k)
    (k : ℕ) :
    radius μ M / r k - 1 ≥ (1 + (2 * μ / (L + μ))) ^ k * (radius μ M / r 0 - 1) := by
  have hq_pos : 0 < (2 * μ / (L + μ)) := by
    have hLμ : 0 < L + μ := by
      nlinarith
    positivity
  have honeq_pos : 0 < 1 + (2 * μ / (L + μ)) := by
    linarith
  have hfactor : 1 - (2 * μ / (L + μ)) / (1 + (2 * μ / (L + μ))) = 1 / (1 + (2 * μ / (L + μ))) := by
    field_simp [honeq_pos.ne']
    ring
  have hk_lt :
      r k < radius μ M :=
    (step_eq_and_radius_lt
      (r := r) (h := h) (μ := μ) (L := L) (M := M)
      hμ hμL hr0 hr_nonneg hopt hrec k).2
  have hgap_rate :=
    gapRatio_hasGeometricRate
      (r := r) (h := h) (μ := μ) (L := L) (M := M)
      hμ hμL hr0 hr_nonneg hopt hrec
  have hgap_bound : gapRatio μ M (r k) ≤ gapRatio μ M (r 0) / (1 + (2 * μ / (L + μ))) ^ k := by
    have hrate_k := hgap_rate.bound k
    rw [hfactor] at hrate_k
    simpa [div_eq_mul_inv] using hrate_k
  have hgapk_pos : 0 < gapRatio μ M (r k) := by
    exact div_pos (hr_pos k) (sub_pos.mpr hk_lt)
  have hgap0_pos : 0 < gapRatio μ M (r 0) := by
    exact div_pos hr0.1 (sub_pos.mpr hr0.2)
  have hpow_pos : 0 < (1 + (2 * μ / (L + μ))) ^ k := by
    exact pow_pos honeq_pos k
  have hpow_mul : gapRatio μ M (r k) * (1 + (2 * μ / (L + μ))) ^ k ≤ gapRatio μ M (r 0) := by
    exact (le_div_iff₀ hpow_pos).mp hgap_bound
  have hinv :
      (1 + (2 * μ / (L + μ))) ^ k / gapRatio μ M (r 0) ≤ 1 / gapRatio μ M (r k) := by
    exact (div_le_div_iff₀ hgap0_pos hgapk_pos).2 <| by
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hpow_mul
  calc
    (1 + (2 * μ / (L + μ))) ^ k * (radius μ M / r 0 - 1)
        = (1 + (2 * μ / (L + μ))) ^ k / gapRatio μ M (r 0) := by
          rw [reciprocal_gapRatio
            (r := r) (μ := μ) (M := M) (k := 0) hr0.1 hr0.2]
          ring
    _ ≤ 1 / gapRatio μ M (r k) := hinv
    _ = radius μ M / r k - 1 := by
          rw [reciprocal_gapRatio
            (r := r) (μ := μ) (M := M) (k := k) (hr_pos k) hk_lt]

/-- For `0 < μ ≤ L`, the one-step estimate with minimizing steps bounds the scaled radius above
by `q * r 0 / (r 0 + (1 + q)^k * (ρ - r 0))`, where `q = 2 * μ / (L + μ)` and `ρ` is the
radius threshold. The trajectory is nonnegative and `0 < r 0 < ρ`. -/
theorem scaledRadius_le_fraction
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hr0 : 0 < r 0 ∧ r 0 < radius μ M)
    (hr_nonneg : ∀ k : ℕ, 0 ≤ r k)
    (hopt : ∀ k : ℕ, IsMinOn (stepFactor μ L M (r k)) (Set.Ioi (0 : ℝ)) (h k))
    (hrec : ∀ k : ℕ, r (k + 1) ≤ stepFactor μ L M (r k) (h k) * r k)
    (k : ℕ) :
    scaledRadius μ L M (r k) ≤ ((2 * μ / (L + μ)) * r 0) / (r 0 + (1 + (2 * μ / (L + μ))) ^ k * (radius μ M - r 0)) := by
  have hq_pos : 0 < (2 * μ / (L + μ)) := by
    have hLμ : 0 < L + μ := by
      nlinarith
    positivity
  have honeq_pos : 0 < 1 + (2 * μ / (L + μ)) := by
    linarith
  have hfactor : 1 - (2 * μ / (L + μ)) / (1 + (2 * μ / (L + μ))) = 1 / (1 + (2 * μ / (L + μ))) := by
    field_simp [honeq_pos.ne']
    ring
  have hk_lt :
      r k < radius μ M :=
    (step_eq_and_radius_lt
      (r := r) (h := h) (μ := μ) (L := L) (M := M)
      hμ hμL hr0 hr_nonneg hopt hrec k).2
  have hgap_rate :=
    gapRatio_hasGeometricRate
      (r := r) (h := h) (μ := μ) (L := L) (M := M)
      hμ hμL hr0 hr_nonneg hopt hrec
  let g : ℝ := r 0 / ((1 + (2 * μ / (L + μ))) ^ k * (radius μ M - r 0))
  have hg_eq : gapRatio μ M (r 0) / (1 + (2 * μ / (L + μ))) ^ k = g := by
    dsimp [g]
    change r 0 / (radius μ M - r 0) / (1 + (2 * μ / (L + μ))) ^ k = r 0 / ((1 + (2 * μ / (L + μ))) ^ k * (radius μ M - r 0))
    field_simp [sub_ne_zero.mpr hr0.2.ne.symm, pow_ne_zero _ honeq_pos.ne']
  have hgap_bound : gapRatio μ M (r k) ≤ g := by
    have hraw : gapRatio μ M (r k) ≤ gapRatio μ M (r 0) / (1 + (2 * μ / (L + μ))) ^ k := by
      have hrate_k := hgap_rate.bound k
      rw [hfactor] at hrate_k
      simpa [div_eq_mul_inv] using hrate_k
    rw [hg_eq] at hraw
    exact hraw
  have hgap_nonneg : 0 ≤ gapRatio μ M (r k) := by
    exact div_nonneg (hr_nonneg k) (sub_nonneg.mpr hk_lt.le)
  have hg_nonneg : 0 ≤ g := by
    dsimp [g]
    exact div_nonneg hr0.1.le <|
      mul_nonneg (pow_nonneg honeq_pos.le _) (sub_nonneg.mpr hr0.2.le)
  have hfrac :
      gapRatio μ M (r k) / (1 + gapRatio μ M (r k)) ≤ g / (1 + g) := by
    have hden_pos : 0 < 1 + gapRatio μ M (r k) := by
      nlinarith
    have hdeng_pos : 0 < 1 + g := by
      nlinarith
    have hcross : gapRatio μ M (r k) * (1 + g) ≤ g * (1 + gapRatio μ M (r k)) := by
      nlinarith [hgap_bound]
    exact (div_le_div_iff₀ hden_pos hdeng_pos).2 <| by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hcross
  have hfrac_q :
      (2 * μ / (L + μ)) * (gapRatio μ M (r k) / (1 + gapRatio μ M (r k))) ≤ (2 * μ / (L + μ)) * (g / (1 + g)) := by
    exact mul_le_mul_of_nonneg_left hfrac hq_pos.le
  have hscaled_eq :
      scaledRadius μ L M (r k) = (2 * μ / (L + μ)) * (gapRatio μ M (r k) / (1 + gapRatio μ M (r k))) := by
    calc
      scaledRadius μ L M (r k) = (2 * μ / (L + μ)) * gapRatio μ M (r k) / (1 + gapRatio μ M (r k)) :=
        scaledRadius_eq_gapRatio_div
          (r := r) (μ := μ) (L := L) (M := M) hμ hμL hk_lt
      _ = (2 * μ / (L + μ)) * (gapRatio μ M (r k) / (1 + gapRatio μ M (r k))) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        ring
  calc
    scaledRadius μ L M (r k) = (2 * μ / (L + μ)) * (gapRatio μ M (r k) / (1 + gapRatio μ M (r k))) := hscaled_eq
    _ ≤ (2 * μ / (L + μ)) * (g / (1 + g)) := hfrac_q
    _ = ((2 * μ / (L + μ)) * r 0) / (r 0 + (1 + (2 * μ / (L + μ))) ^ k * (radius μ M - r 0)) := by
          dsimp [g]
          field_simp [sub_ne_zero.mpr hr0.2.ne.symm, pow_ne_zero _ honeq_pos.ne']
          ring

/-- For `0 < μ ≤ L`, the one-step estimate with minimizing steps bounds the scaled radius above
by `(q * r 0 / (ρ - r 0)) * (1 / (1 + q))^k`, where `q = 2 * μ / (L + μ)` and `ρ` is the
radius threshold. The trajectory is nonnegative and `0 < r 0 < ρ`. -/
theorem scaledRadius_le_geometric
    (hμ : 0 < μ) (hμL : μ ≤ L)
    (hr0 : 0 < r 0 ∧ r 0 < radius μ M)
    (hr_nonneg : ∀ k : ℕ, 0 ≤ r k)
    (hopt : ∀ k : ℕ, IsMinOn (stepFactor μ L M (r k)) (Set.Ioi (0 : ℝ)) (h k))
    (hrec : ∀ k : ℕ, r (k + 1) ≤ stepFactor μ L M (r k) (h k) * r k)
    (k : ℕ) :
    scaledRadius μ L M (r k) ≤ (((2 * μ / (L + μ)) * r 0) / (radius μ M - r 0)) * (1 / (1 + (2 * μ / (L + μ)))) ^ k := by
  have hq_pos : 0 < (2 * μ / (L + μ)) := by
    have hLμ : 0 < L + μ := by
      nlinarith
    positivity
  have honeq_pos : 0 < 1 + (2 * μ / (L + μ)) := by
    linarith
  have hnum_nonneg : 0 ≤ (2 * μ / (L + μ)) * r 0 := by
    exact mul_nonneg hq_pos.le hr0.1.le
  have hden_pos : 0 < (1 + (2 * μ / (L + μ))) ^ k * (radius μ M - r 0) := by
    exact mul_pos (pow_pos honeq_pos _) (sub_pos.mpr hr0.2)
  have hfirst :=
    scaledRadius_le_fraction
      (r := r) (h := h) (μ := μ) (L := L) (M := M)
      hμ hμL hr0 hr_nonneg hopt hrec k
  have hden_le :
      (1 + (2 * μ / (L + μ))) ^ k * (radius μ M - r 0)
        ≤ r 0 + (1 + (2 * μ / (L + μ))) ^ k * (radius μ M - r 0) := by
    nlinarith [hr0.1]
  calc
    scaledRadius μ L M (r k) ≤ ((2 * μ / (L + μ)) * r 0) / (r 0 + (1 + (2 * μ / (L + μ))) ^ k * (radius μ M - r 0)) := hfirst
    _ ≤ ((2 * μ / (L + μ)) * r 0) / ((1 + (2 * μ / (L + μ))) ^ k * (radius μ M - r 0)) := by
          exact div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le
    _ = (((2 * μ / (L + μ)) * r 0) / (radius μ M - r 0)) * (1 / (1 + (2 * μ / (L + μ)))) ^ k := by
          rw [one_div_pow]
          field_simp [sub_ne_zero.mpr hr0.2.ne.symm, pow_ne_zero _ honeq_pos.ne']

end GradientDescent.LocalRadius
