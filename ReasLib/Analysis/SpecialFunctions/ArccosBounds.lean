/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.Deriv

/-!
# Lower bounds for the arccosine

The arccosine is convex on `[-1, 0]`, so every tangent based at an interior
point gives a lower bound on that interval. On `[-1, 1]`, the normalized value
`arccos t / π` is bounded below by `(1 - t) / 2` times a uniform constant
strictly greater than `0.87856`. This comparison is used in Goemans–Williamson
rounding for weighted max-cut.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*
  (2014), Section 10.2.
-/

public section

namespace Real

/-- The normalized value of `arccos (-1 / 2)` is `2 / 3`. -/
private lemma arccos_neg_half_div_pi_eq_two_thirds :
    Real.arccos (-(1 : ℝ) / 2) / Real.pi = (2 : ℝ) / 3 := by
  have hcos : Real.cos (2 * Real.pi / 3) = -(1 : ℝ) / 2 := by
    calc
      Real.cos (2 * Real.pi / 3) = Real.cos (Real.pi - Real.pi / 3) := by congr 1; ring
      _ = -Real.cos (Real.pi / 3) := by rw [Real.cos_pi_sub]
      _ = -(1 : ℝ) / 2 := by rw [Real.cos_pi_div_three]; norm_num
  have harccos :
      Real.arccos (-(1 : ℝ) / 2) = 2 * Real.pi / 3 := by
    refine Real.arccos_eq_of_eq_cos ?_ ?_ hcos.symm
    · positivity
    · have hpi_pos : 0 < Real.pi := Real.pi_pos
      nlinarith
  rw [harccos]
  field_simp [Real.pi_ne_zero]

/-- The normalized value of `arccos (1 / 2)` is `1 / 3`. -/
private lemma arccos_half_div_pi_eq_one_third :
    Real.arccos ((1 : ℝ) / 2) / Real.pi = (1 : ℝ) / 3 := by
  have harccos :
      Real.arccos ((1 : ℝ) / 2) = Real.pi / 3 := by
    refine Real.arccos_eq_of_eq_cos ?_ ?_ ?_
    · positivity
    · have hpi_pos : 0 < Real.pi := Real.pi_pos
      nlinarith
    · simp
  rw [harccos]
  field_simp [Real.pi_ne_zero]

/-- On `[0, π / 2]`, the cosine graph lies above the chord from
`(0, 1)` to `(π / 2, 0)`. -/
private lemma cos_ge_one_sub_two_mul_div_pi
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 2)) :
    1 - 2 * θ / Real.pi ≤ Real.cos θ := by
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    Real.one_sub_mul_le_cos hθ.1 hθ.2

/-- On `[0, π / 3]`, the cosine graph lies above the chord from
`(0, 1)` to `(π / 3, 1 / 2)`. -/
private lemma cos_ge_one_sub_three_mul_div_two_pi
    {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) (Real.pi / 3)) :
    1 - 3 * θ / (2 * Real.pi) ≤ Real.cos θ := by
  have hconcave :
      ConcaveOn ℝ (Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) Real.cos :=
    strictConcaveOn_cos_Icc.concaveOn
  have hzero : (0 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> nlinarith [Real.pi_pos]
  have hthird : Real.pi / 3 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    constructor <;> nlinarith [Real.pi_pos]
  have hb_nonneg : 0 ≤ 3 * θ / Real.pi := by
    exact div_nonneg (by nlinarith [hθ.1]) Real.pi_pos.le
  have ha_nonneg : 0 ≤ 1 - 3 * θ / Real.pi := by
    have hratio_le : 3 * θ / Real.pi ≤ 1 := by
      refine (div_le_iff₀ Real.pi_pos).2 ?_
      nlinarith [hθ.2]
    linarith
  have hab : (1 - 3 * θ / Real.pi) + 3 * θ / Real.pi = 1 := by
    ring
  have hcos :=
    hconcave.2 hzero hthird ha_nonneg hb_nonneg hab
  have hpoint :
      (1 - 3 * θ / Real.pi) * (0 : ℝ) +
          (3 * θ / Real.pi) * (Real.pi / 3) =
        θ := by
    field_simp [Real.pi_ne_zero]
    ring
  have hline :
      (1 - 3 * θ / Real.pi) * Real.cos 0 +
          (3 * θ / Real.pi) * Real.cos (Real.pi / 3) =
        1 - 3 * θ / (2 * Real.pi) := by
    rw [Real.cos_zero, Real.cos_pi_div_three]
    field_simp [Real.pi_ne_zero]
    ring
  -- The concavity inequality is exactly the chord bound after identifying the affine parameter.
  calc
    1 - 3 * θ / (2 * Real.pi) =
        (1 - 3 * θ / Real.pi) * Real.cos 0 +
          (3 * θ / Real.pi) * Real.cos (Real.pi / 3) := by
      symm
      exact hline
    _ ≤ Real.cos ((1 - 3 * θ / Real.pi) * (0 : ℝ) +
          (3 * θ / Real.pi) * (Real.pi / 3)) := hcos
    _ = Real.cos θ := by rw [hpoint]

/-- The real arccosine is convex on the interval `[-1, 0]`. -/
lemma arccos_convexOn_nonpos : ConvexOn ℝ (Set.Icc (-1 : ℝ) 0) Real.arccos := by
  -- Promote monotonicity of the explicit derivative on `(-1, 0)` to convexity on `[-1, 0]`.
  refine MonotoneOn.convexOn_of_deriv (D := Set.Icc (-1 : ℝ) 0) (convex_Icc (-1 : ℝ) 0)
    Real.continuous_arccos.continuousOn ?_ ?_
  · intro x hx
    have hx' : x ∈ Set.Ioo (-1 : ℝ) 0 := by simpa using hx
    have hdiff : DifferentiableAt ℝ Real.arccos x := by
      exact Real.differentiableAt_arccos.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
    exact hdiff.differentiableWithinAt
  · intro x hx y hy hxy
    have hx' : x ∈ Set.Ioo (-1 : ℝ) 0 := by simpa using hx
    have hy' : y ∈ Set.Ioo (-1 : ℝ) 0 := by simpa using hy
    have hsub : 1 - x ^ 2 ≤ 1 - y ^ 2 := by
      nlinarith [hx'.2, hy'.2, hxy]
    have hx_pos : 0 < 1 - x ^ 2 := by
      nlinarith [hx'.1, hx'.2]
    have hy_pos : 0 < 1 - y ^ 2 := by
      nlinarith [hy'.1, hy'.2]
    have hsqrt :
        Real.sqrt (1 - x ^ 2) ≤ Real.sqrt (1 - y ^ 2) := by
      exact Real.sqrt_le_sqrt hsub
    have hsqrt_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hx_pos
    have hrecip :
        1 / Real.sqrt (1 - y ^ 2) ≤ 1 / Real.sqrt (1 - x ^ 2) := by
      exact one_div_le_one_div_of_le hsqrt_pos hsqrt
    simpa [Real.deriv_arccos] using neg_le_neg hrecip

/-- On `[-1, 0]`, every tangent line to `Real.arccos` at an interior
point is a global lower bound. -/
lemma arccos_tangentLowerBound_nonpos
    {x₀ t : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 0) (ht : t ∈ Set.Icc (-1 : ℝ) 0) :
    Real.arccos x₀ - (1 / Real.sqrt (1 - x₀ ^ 2)) * (t - x₀) ≤
      Real.arccos t := by
  let S : Set ℝ := Set.Icc (-1 : ℝ) 0
  have hx₀S : x₀ ∈ S := ⟨hx₀.1.le, hx₀.2.le⟩
  have hderiv : HasDerivAt Real.arccos (-(1 / Real.sqrt (1 - x₀ ^ 2))) x₀ := by
    exact Real.hasDerivAt_arccos (by linarith [hx₀.1]) (by linarith [hx₀.2])
  rcases lt_trichotomy t x₀ with htlt | rfl | hxt
  · have hslope :
        slope Real.arccos t x₀ ≤ -(1 / Real.sqrt (1 - x₀ ^ 2)) := by
      exact arccos_convexOn_nonpos.slope_le_of_hasDerivAt
        (x := t) (y := x₀) ht hx₀S htlt hderiv
    have hmul :
        (Real.arccos x₀ - Real.arccos t) / (x₀ - t) ≤
          -(1 / Real.sqrt (1 - x₀ ^ 2)) := by
      simpa [slope_def_field] using hslope
    have hpos : 0 < x₀ - t := sub_pos.mpr htlt
    have hmul' := mul_le_mul_of_nonneg_right hmul hpos.le
    have hmain :
        Real.arccos x₀ - Real.arccos t ≤
          (-(1 / Real.sqrt (1 - x₀ ^ 2))) * (x₀ - t) := by
      simpa [div_eq_mul_inv, hpos.ne', mul_comm, mul_left_comm, mul_assoc] using hmul'
    linarith
  · simp
  · have hslope :
        -(1 / Real.sqrt (1 - x₀ ^ 2)) ≤ slope Real.arccos x₀ t := by
      exact arccos_convexOn_nonpos.le_slope_of_hasDerivAt
        (x := x₀) (y := t) hx₀S ht hxt hderiv
    have hmul :
        -(1 / Real.sqrt (1 - x₀ ^ 2)) ≤
          (Real.arccos t - Real.arccos x₀) / (t - x₀) := by
      simpa [slope_def_field] using hslope
    have hpos : 0 < t - x₀ := sub_pos.mpr hxt
    have hmul' := mul_le_mul_of_nonneg_right hmul hpos.le
    have hmain :
        (-(1 / Real.sqrt (1 - x₀ ^ 2))) * (t - x₀) ≤
          Real.arccos t - Real.arccos x₀ := by
      simpa [div_eq_mul_inv, hpos.ne', mul_comm, mul_left_comm, mul_assoc] using hmul'
    linarith

/-- On `[-1 / 2, 0]`, the tangent line at `t = -1 / 2` already gives a
strict lower bound stronger than the textbook coefficient. -/
private lemma gwArccosMiddleNegativeStrictBaseBound
    {t : ℝ} (ht : t ∈ Set.Icc (-(1 : ℝ) / 2) 0) :
    ((87856 : ℝ) / 100000) * ((1 - t) / 2) <
      Real.arccos t / Real.pi := by
  have ht_nonpos : t ∈ Set.Icc (-1 : ℝ) 0 := ⟨by nlinarith [ht.1], ht.2⟩
  have htan :=
    arccos_tangentLowerBound_nonpos
      (x₀ := -(1 : ℝ) / 2)
      (by constructor <;> norm_num)
      ht_nonpos
  have hsqrt_three :
      Real.sqrt (1 - (-(1 : ℝ) / 2) ^ 2) = Real.sqrt 3 / 2 := by
    rw [show 1 - (-(1 : ℝ) / 2) ^ 2 = (3 : ℝ) / 4 by norm_num]
    rw [Real.sqrt_div (by positivity)]
    have hsqrt_four : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq_eq_abs]
      norm_num
    rw [hsqrt_four]
  have hline :
      (Real.arccos (-(1 : ℝ) / 2) -
          (1 / Real.sqrt (1 - (-(1 : ℝ) / 2) ^ 2)) * (t - (-(1 : ℝ) / 2))) / Real.pi =
        (2 : ℝ) / 3 - (2 / (Real.pi * Real.sqrt 3)) * (t + (1 : ℝ) / 2) := by
    have hsqrt_three_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.2 (by positivity)
    rw [sub_div, arccos_neg_half_div_pi_eq_two_thirds, hsqrt_three]
    field_simp [Real.pi_ne_zero, hsqrt_three_ne]
    ring
  have hline_lt :
      ((87856 : ℝ) / 100000) * ((1 - t) / 2) <
        (2 : ℝ) / 3 - (2 / (Real.pi * Real.sqrt 3)) * (t + (1 : ℝ) / 2) := by
    have hslope_nonneg :
        0 ≤ ((87856 : ℝ) / 100000) / 2 - 2 / (Real.pi * Real.sqrt 3) := by
      have hsqrt_three_gt : (5 : ℝ) / 3 < Real.sqrt 3 := by
        have hsq : ((5 : ℝ) / 3) ^ 2 < 3 := by norm_num
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by positivity), Real.sqrt_nonneg 3]
      have hden_gt : (5 : ℝ) < Real.pi * Real.sqrt 3 := by
        nlinarith [Real.pi_gt_three, hsqrt_three_gt]
      have hden_pos : 0 < Real.pi * Real.sqrt 3 := by positivity
      have hfrac_lt : 2 / (Real.pi * Real.sqrt 3) < (2 : ℝ) / 5 := by
        refine (div_lt_iff₀ hden_pos).2 ?_
        nlinarith
      nlinarith
    have hleft :
        ((87856 : ℝ) / 100000) * ((1 - (-(1 : ℝ) / 2)) / 2) <
          (2 : ℝ) / 3 - (2 / (Real.pi * Real.sqrt 3)) * ((-(1 : ℝ) / 2) + (1 : ℝ) / 2) := by
      norm_num
    have hmono :
        ((87856 : ℝ) / 100000) * ((1 - t) / 2) -
            ((2 : ℝ) / 3 - (2 / (Real.pi * Real.sqrt 3)) * (t + (1 : ℝ) / 2)) ≤
          ((87856 : ℝ) / 100000) * ((1 - (-(1 : ℝ) / 2)) / 2) -
            ((2 : ℝ) / 3 -
              (2 / (Real.pi * Real.sqrt 3)) * ((-(1 : ℝ) / 2) + (1 : ℝ) / 2)) := by
      have ht' : -(1 : ℝ) / 2 ≤ t := ht.1
      nlinarith
    linarith
  -- Divide the tangent inequality by `π` and compare it to the target linear form.
  have htan_div :
      (Real.arccos (-(1 : ℝ) / 2) -
          (1 / Real.sqrt (1 - (-(1 : ℝ) / 2) ^ 2)) * (t - (-(1 : ℝ) / 2))) / Real.pi ≤
        Real.arccos t / Real.pi := by
    exact div_le_div_of_nonneg_right htan Real.pi_pos.le
  calc
    ((87856 : ℝ) / 100000) * ((1 - t) / 2) <
        (2 : ℝ) / 3 - (2 / (Real.pi * Real.sqrt 3)) * (t + (1 : ℝ) / 2) := hline_lt
    _ =
        (Real.arccos (-(1 : ℝ) / 2) -
          (1 / Real.sqrt (1 - (-(1 : ℝ) / 2) ^ 2)) * (t - (-(1 : ℝ) / 2))) / Real.pi := by
      symm
      exact hline
    _ ≤ Real.arccos t / Real.pi := htan_div

/-- On the right interval `[1 / 2, 1]`, the normalized arccos value
dominates the stronger coefficient `4 / 3`. -/
private lemma gwArccosRightInterval_margin
    {t : ℝ} (ht : t ∈ Set.Icc ((1 : ℝ) / 2) 1) :
    ((4 : ℝ) / 3) * ((1 - t) / 2) ≤ Real.arccos t / Real.pi := by
  have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · nlinarith [ht.1]
    · exact ht.2
  have harccos_half :
      Real.arccos ((1 : ℝ) / 2) = Real.pi / 3 := by
    refine Real.arccos_eq_of_eq_cos ?_ ?_ ?_
    · positivity
    · nlinarith [Real.pi_pos]
    · simp
  have hθ :
      Real.arccos t ∈ Set.Icc (0 : ℝ) (Real.pi / 3) := by
    constructor
    · exact Real.arccos_nonneg t
    · calc
        Real.arccos t ≤ Real.arccos ((1 : ℝ) / 2) := Real.arccos_le_arccos ht.1
        _ = Real.pi / 3 := harccos_half
  have hChord :
      1 - 3 * Real.arccos t / (2 * Real.pi) ≤ t := by
    -- Apply the cosine chord bound at `θ = arccos t`.
    simpa [Real.cos_arccos ht_mem.1 ht_mem.2] using
      (cos_ge_one_sub_three_mul_div_two_pi (θ := Real.arccos t) hθ)
  -- Rearranging the chord inequality gives the strengthened right-end coefficient `4 / 3`.
  have hscaled : 2 * (1 - t) ≤ (3 * Real.arccos t) / Real.pi := by
    have hstep : 1 - t ≤ (3 * Real.arccos t) / (2 * Real.pi) := by
      linarith [hChord]
    calc
      2 * (1 - t) ≤ 2 * ((3 * Real.arccos t) / (2 * Real.pi)) := by
        gcongr
      _ = (3 * Real.arccos t) / Real.pi := by
        field_simp [Real.pi_ne_zero]
  have hmain : (2 * (1 - t)) / 3 ≤ Real.arccos t / Real.pi := by
    refine (div_le_iff₀ (show (0 : ℝ) < 3 by norm_num)).2 ?_
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hscaled
  convert hmain using 1
  all_goals ring

/-- The rational quartic controlling the tight central part of the scalar arccos estimate is positive
on `[1 / 2, 442 / 625]`. -/
private lemma gwArccosCentralPolynomial_pos
    {x : ℝ} (hx : x ∈ Set.Icc ((1 : ℝ) / 2) (442 / 625)) :
    let p : ℝ := 3141592 / 1000000
    let A : ℝ := 3 / 4 - ((87856 : ℝ) / 100000) * (1 + x) / 2
    0 < (1 + p * A) ^ 2 * x ^ 2 - (1 - p * A) ^ 2 * (1 - x ^ 2) := by
  -- On each short interval, use the positive Bernstein coefficients of the quartic.
  dsimp
  by_cases hx_two_thirds : x ≤ (2 : ℝ) / 3
  · let y : ℝ := 6 * (x - 1 / 2)
    have hy : y ∈ Set.Icc (0 : ℝ) 1 := by
      dsimp [y]
      constructor <;> nlinarith [hx.1]
    have hbernstein :
      (1 + (3141592 / 1000000 : ℝ) *
          (3 / 4 - (87856 / 100000 : ℝ) * (1 + x) / 2)) ^ 2 * x ^ 2 -
          (1 - (3141592 / 1000000 : ℝ) *
          (3 / 4 - (87856 / 100000 : ℝ) * (1 + x) / 2)) ^ 2 * (1 - x ^ 2) =
        (612020242732561871 / 19531250000000000000 : ℝ) * (1 - y) ^ 4 +
        4 * (1344238859713322281 / 58593750000000000000 : ℝ) * y * (1 - y) ^ 3 +
        6 * (752584837299763039 / 58593750000000000000 : ℝ) * y ^ 2 * (1 - y) ^ 2 +
        4 * (95533239753748261 / 26367187500000000000 : ℝ) * y ^ 3 * (1 - y) +
        (1578831004346111 / 1977539062500000000 : ℝ) * y ^ 4 := by
      dsimp [y]
      ring
    rw [hbernstein]
    by_cases hy_one : y = 1
    · simp [hy_one]
    · have hy_lt_one : y < 1 := lt_of_le_of_ne hy.2 hy_one
      have hy_gap_pos : 0 < 1 - y := sub_pos.mpr hy_lt_one
      have hy_nonneg : 0 ≤ y := hy.1
      positivity
  · by_cases hx_sixty_nine : x ≤ (69 : ℝ) / 100
    · let y : ℝ := (300 / 7 : ℝ) * (x - 2 / 3)
      have hy : y ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp [y]
        constructor <;> nlinarith [hx_two_thirds]
      have hbernstein :
        (1 + (3141592 / 1000000 : ℝ) *
            (3 / 4 - (87856 / 100000 : ℝ) * (1 + x) / 2)) ^ 2 * x ^ 2 -
            (1 - (3141592 / 1000000 : ℝ) *
            (3 / 4 - (87856 / 100000 : ℝ) * (1 + x) / 2)) ^ 2 * (1 - x ^ 2) =
          (1578831004346111 / 1977539062500000000 : ℝ) * (1 - y) ^ 4 +
          4 * (531178885026806533 / 1318359375000000000000 : ℝ) * y * (1 - y) ^ 3 +
          6 * (19453176549427091671 / 146484375000000000000000 : ℝ) * y ^ 2 * (1 - y) ^ 2 +
          4 * (3907683072952317963 / 1220703125000000000000000 : ℝ) * y ^ 3 * (1 - y) +
          (3709232403887551848201 / 122070312500000000000000000 : ℝ) * y ^ 4 := by
        dsimp [y]
        ring
      rw [hbernstein]
      by_cases hy_one : y = 1
      · simp [hy_one]
      · have hy_lt_one : y < 1 := lt_of_le_of_ne hy.2 hy_one
        have hy_gap_pos : 0 < 1 - y := sub_pos.mpr hy_lt_one
        have hy_nonneg : 0 ≤ y := hy.1
        positivity
    · let y : ℝ := (62500 / 1075 : ℝ) * (x - 69 / 100)
      have hy : y ∈ Set.Icc (0 : ℝ) 1 := by
        dsimp [y]
        constructor <;> nlinarith [hx_sixty_nine, hx.2]
      have hbernstein :
        (1 + (3141592 / 1000000 : ℝ) *
            (3 / 4 - (87856 / 100000 : ℝ) * (1 + x) / 2)) ^ 2 * x ^ 2 -
            (1 - (3141592 / 1000000 : ℝ) *
            (3 / 4 - (87856 / 100000 : ℝ) * (1 + x) / 2)) ^ 2 * (1 - x ^ 2) =
          (3709232403887551848201 / 122070312500000000000000000 : ℝ) * (1 - y) ^ 4 +
          4 * (38471340683597530718943 / 762939453125000000000000000 : ℝ) * y * (1 - y) ^ 3 +
          6 * (2968931672240166148487421 / 19073486328125000000000000000 : ℝ) *
              y ^ 2 * (1 - y) ^ 2 +
          4 * (21016709926537112587857889 / 59604644775390625000000000000 : ℝ) * y ^ 3 * (1 - y) +
          (60359979010941260269813263 / 93132257461547851562500000000 : ℝ) * y ^ 4 := by
        dsimp [y]
        ring
      rw [hbernstein]
      by_cases hy_one : y = 1
      · simp [hy_one]
      · have hy_lt_one : y < 1 := lt_of_le_of_ne hy.2 hy_one
        have hy_gap_pos : 0 < 1 - y := sub_pos.mpr hy_lt_one
        have hy_nonneg : 0 ≤ y := hy.1
        positivity

/-- The far-left subinterval satisfies the strict scalar arccos bound by the tangent line at
`-√2 / 2`. -/
private lemma gwArccosFarLeftIntervalStrictBaseBound
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) (-(1 : ℝ) / 2))
    (hfar : Real.sqrt 2 / 2 < -t) :
    ((87856 : ℝ) / 100000) * ((1 - t) / 2) <
      Real.arccos t / Real.pi := by
  let x : ℝ := -t
  have hx_lower : Real.sqrt 2 / 2 < x := by simpa [x] using hfar
  have htwo_nonneg : (0 : ℝ) ≤ 2 := by norm_num
  have htwo_pos : (0 : ℝ) < 2 := by norm_num
  have hsqrt_two_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 htwo_pos
  have hsqrt_two_nonneg : 0 ≤ Real.sqrt 2 := hsqrt_two_pos.le
  have hsqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt htwo_nonneg
  have hx₀ : -(Real.sqrt 2 / 2) ∈ Set.Ioo (-1 : ℝ) 0 := by
    have hsqrt_two_lt_two : Real.sqrt 2 < 2 := by
      nlinarith only [hsqrt_two_sq, hsqrt_two_nonneg]
    constructor
    · nlinarith only [hsqrt_two_lt_two]
    · exact neg_neg_of_pos (div_pos hsqrt_two_pos htwo_pos)
  have hneg_half_nonpos : (-(1 : ℝ) / 2) ≤ 0 := by norm_num
  have ht_nonpos : t ∈ Set.Icc (-1 : ℝ) 0 :=
    ⟨ht.1, ht.2.trans hneg_half_nonpos⟩
  have htan := arccos_tangentLowerBound_nonpos hx₀ ht_nonpos
  have hsqrt_half :
      Real.sqrt (1 - (-(Real.sqrt 2 / 2)) ^ 2) = Real.sqrt 2 / 2 := by
    have hinside : 1 - (-(Real.sqrt 2 / 2)) ^ 2 = (1 : ℝ) / 2 := by
      nlinarith only [hsqrt_two_sq]
    have hhalf_sq : (1 : ℝ) / 2 = (Real.sqrt 2 / 2) ^ 2 := by
      nlinarith only [hsqrt_two_sq]
    have hhalf_nonneg : 0 ≤ Real.sqrt 2 / 2 := by positivity
    rw [hinside, hhalf_sq, Real.sqrt_sq hhalf_nonneg]
  have harccos_sqrt :
      Real.arccos (-(Real.sqrt 2 / 2)) = 3 * Real.pi / 4 := by
    rw [Real.arccos_neg]
    have hsqrt_mem : Real.sqrt 2 / 2 ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor <;> nlinarith
    have hbase : Real.arccos (Real.sqrt 2 / 2) = Real.pi / 4 := by
      have hangle_nonneg : 0 ≤ Real.pi / 4 := by positivity
      have hangle_le_pi : Real.pi / 4 ≤ Real.pi := by nlinarith [Real.pi_pos]
      refine Real.arccos_eq_of_eq_cos hangle_nonneg hangle_le_pi ?_
      simp
    rw [hbase]
    ring
  have hsqrt_two_lower : (1414213 : ℝ) / 1000000 < Real.sqrt 2 := by
    nlinarith
  have hpi_upper := Real.pi_lt_d6
  have hpi_upper' : Real.pi < (3141593 : ℝ) / 1000000 := by
    norm_num at hpi_upper ⊢
    exact hpi_upper
  have hsqrt_two_upper : Real.sqrt 2 < (1414214 : ℝ) / 1000000 := by
    nlinarith only [hsqrt_two_sq, hsqrt_two_nonneg]
  have hpi_sqrt_upper :
      Real.pi * Real.sqrt 2 <
        ((3141593 : ℝ) / 1000000) * ((1414214 : ℝ) / 1000000) := by
    have hfirst :
        Real.pi * Real.sqrt 2 <
          ((3141593 : ℝ) / 1000000) * Real.sqrt 2 :=
      mul_lt_mul_of_pos_right hpi_upper' hsqrt_two_pos
    have hsecond :
        ((3141593 : ℝ) / 1000000) * Real.sqrt 2 <
          ((3141593 : ℝ) / 1000000) * ((1414214 : ℝ) / 1000000) := by
      have hpi_rational_pos : (0 : ℝ) < 3141593 / 1000000 := by norm_num
      exact mul_lt_mul_of_pos_left hsqrt_two_upper hpi_rational_pos
    exact hfirst.trans hsecond
  have hcoefficient_neg :
      (351424 : ℝ) * Real.pi * Real.sqrt 2 - 1600000 < 0 := by
    nlinarith only [hpi_sqrt_upper]
  have ht_lt : t < -(Real.sqrt 2 / 2) := by linarith only [hx_lower]
  have hlinear_gain :
      (-(Real.sqrt 2 / 2)) *
          ((351424 : ℝ) * Real.pi * Real.sqrt 2 - 1600000) <
        t * ((351424 : ℝ) * Real.pi * Real.sqrt 2 - 1600000) :=
    mul_lt_mul_of_neg_right ht_lt hcoefficient_neg
  have hbase_factor_pos :
      0 < (248576 : ℝ) * Real.sqrt 2 - 351424 := by
    nlinarith only [hsqrt_two_lower]
  have hbase_product_pos :
      0 < Real.pi * ((248576 : ℝ) * Real.sqrt 2 - 351424) :=
    mul_pos Real.pi_pos hbase_factor_pos
  have hsqrt_two_sq_pi :
      Real.pi * (Real.sqrt 2) ^ 2 = Real.pi * 2 :=
    congrArg (fun y : ℝ ↦ Real.pi * y) hsqrt_two_sq
  have hscaled_eq :
      100000 * 2 *
            (3 * Real.pi * Real.sqrt 2 - 4 * (t * 2 - -Real.sqrt 2)) -
          87856 * (1 - t) * Real.pi * 4 * Real.sqrt 2 =
        Real.pi * ((248576 : ℝ) * Real.sqrt 2 - 351424) +
          (t * ((351424 : ℝ) * Real.pi * Real.sqrt 2 - 1600000) -
            (-(Real.sqrt 2 / 2)) *
              ((351424 : ℝ) * Real.pi * Real.sqrt 2 - 1600000)) := by
    nlinarith only [hsqrt_two_sq_pi]
  have hscaled_pos :
      0 <
        100000 * 2 *
            (3 * Real.pi * Real.sqrt 2 - 4 * (t * 2 - -Real.sqrt 2)) -
          87856 * (1 - t) * Real.pi * 4 * Real.sqrt 2 := by
    rw [hscaled_eq]
    exact add_pos hbase_product_pos (sub_pos.mpr hlinear_gain)
  have hline_strict :
      ((87856 : ℝ) / 100000) * ((1 - t) / 2) <
        (Real.arccos (-(Real.sqrt 2 / 2)) -
          (1 / Real.sqrt (1 - (-(Real.sqrt 2 / 2)) ^ 2)) *
            (t - (-(Real.sqrt 2 / 2)))) / Real.pi := by
    rw [harccos_sqrt, hsqrt_half]
    have hpi_pos := Real.pi_pos
    field_simp [Real.pi_ne_zero, ne_of_gt hsqrt_two_pos]
    nlinarith only [hscaled_pos]
  have htan_div :
      (Real.arccos (-(Real.sqrt 2 / 2)) -
          (1 / Real.sqrt (1 - (-(Real.sqrt 2 / 2)) ^ 2)) *
            (t - (-(Real.sqrt 2 / 2)))) / Real.pi ≤ Real.arccos t / Real.pi :=
    div_le_div_of_nonneg_right htan Real.pi_pos.le
  exact hline_strict.trans_le htan_div

/-- The numerically tight left interval `[-1, -1 / 2]` still satisfies
the textbook scalar lower bound. -/
private lemma gwArccosLeftIntervalStrictBaseBound
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) (-(1 : ℝ) / 2)) :
    ((87856 : ℝ) / 100000) * ((1 - t) / 2) <
      Real.arccos t / Real.pi := by
  -- Write `x = -t`; the central and far-left ranges use different stable lower bounds.
  let x : ℝ := -t
  have hx : x ∈ Set.Icc ((1 : ℝ) / 2) 1 := by
    dsimp [x]
    constructor <;> linarith [ht.1, ht.2]
  by_cases hx_central : x ≤ Real.sqrt 2 / 2
  · let s : ℝ := Real.sqrt (1 - x ^ 2)
    let q : ℝ := (s - x) / (s + x)
    let p : ℝ := 3141592 / 1000000
    let A : ℝ := 3 / 4 - ((87856 : ℝ) / 100000) * (1 + x) / 2
    have htwo_nonneg : (0 : ℝ) ≤ 2 := by norm_num
    have hsqrt_two_nonneg : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hsqrt_two_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt htwo_nonneg
    have hx_lt_one : x < 1 := by
      have hsqrt_two_lt_two : Real.sqrt 2 < 2 := by
        nlinarith
      nlinarith
    have hx_pos : 0 < x := by linarith [hx.1]
    have hs_sq : s ^ 2 = 1 - x ^ 2 := by
      dsimp [s]
      rw [Real.sq_sqrt]
      nlinarith [hx.1, hx.2]
    have hs_pos : 0 < s := by
      dsimp [s]
      refine Real.sqrt_pos.mpr ?_
      nlinarith [hx.1, hx_lt_one]
    have hx_le_s : x ≤ s := by
      have hx_nonneg : 0 ≤ x := by linarith [hx.1]
      nlinarith [hs_sq, Real.sqrt_nonneg (1 - x ^ 2)]
    have hs_plus_x_pos : 0 < s + x := by positivity
    have hs_plus_x_nonneg : 0 ≤ s + x := hs_plus_x_pos.le
    have hq_nonneg : 0 ≤ q := by
      dsimp [q]
      exact div_nonneg (sub_nonneg.mpr hx_le_s) hs_plus_x_nonneg
    have harctan_le : Real.arctan q ≤ q := by
      have harctan_nonneg : 0 ≤ Real.arctan q := Real.arctan_nonneg.mpr hq_nonneg
      have harctan_lt : Real.arctan q < Real.pi / 2 := Real.arctan_lt_pi_div_two q
      have htan := Real.le_tan harctan_nonneg harctan_lt
      simpa using htan
    have harcsin : Real.arcsin x = Real.pi / 4 - Real.arctan q := by
      have hx_Ioo : x ∈ Set.Ioo (-(1 : ℝ)) 1 := by
        constructor
        · linarith [hx.1]
        · exact hx_lt_one
      have harcsin_arctan := Real.arcsin_eq_arctan hx_Ioo
      have hsqrt : Real.sqrt (1 - x ^ 2) = s := rfl
      have hratio : x / s = (1 - q) / (1 + q) := by
        dsimp [q]
        field_simp [ne_of_gt hs_pos, ne_of_gt hs_plus_x_pos]
        nlinarith [hs_sq]
      have hq_lt_one : q < 1 := by
        dsimp [q]
        refine (div_lt_one hs_plus_x_pos).2 ?_
        nlinarith [hx.1]
      have hnegq_mul_one_lt : (-q) * 1 < 1 := by
        nlinarith
      have hadd := Real.arctan_add (x := -q) (y := 1) hnegq_mul_one_lt
      rw [Real.arctan_one, Real.arctan_neg] at hadd
      calc
        Real.arcsin x = Real.arctan (x / s) := by
          rw [harcsin_arctan, hsqrt]
        _ = Real.arctan ((1 - q) / (1 + q)) := congrArg Real.arctan hratio
        _ = -Real.arctan q + Real.pi / 4 := by
          simpa [sub_eq_add_neg, add_comm] using hadd.symm
        _ = Real.pi / 4 - Real.arctan q := by ring
    have hsqrt_two_lt : Real.sqrt 2 / 2 < (442 : ℝ) / 625 := by
      nlinarith
    have hx_poly : x ∈ Set.Icc ((1 : ℝ) / 2) (442 / 625) :=
      ⟨hx.1, hx_central.trans_lt hsqrt_two_lt |>.le⟩
    have hpoly := gwArccosCentralPolynomial_pos hx_poly
    have hA_pos : 0 < A := by
      dsimp [A]
      nlinarith [hx.2]
    have hp_pos : 0 < p := by norm_num [p]
    have hp_lt_pi : p < Real.pi := by
      have hpi_lower := Real.pi_gt_d6
      norm_num [p] at hpi_lower ⊢
      exact hpi_lower
    have hpA_lt_one : p * A < 1 := by
      dsimp [p, A]
      nlinarith [hx.1]
    have hright_pos : 0 < (1 + p * A) * x := by
      exact mul_pos (by nlinarith [hp_pos, hA_pos]) hx_pos
    have hleft_nonneg : 0 ≤ (1 - p * A) * s := by
      exact mul_nonneg (by linarith) hs_pos.le
    have hsquare_lt : ((1 - p * A) * s) ^ 2 < ((1 + p * A) * x) ^ 2 := by
      have hpoly' :
          0 < (1 + p * A) ^ 2 * x ^ 2 - (1 - p * A) ^ 2 * (1 - x ^ 2) := by
        simpa [p, A] using hpoly
      nlinarith [hs_sq]
    have hratio_lt : q < p * A := by
      have hlinear : (1 - p * A) * s < (1 + p * A) * x := by
        exact (sq_lt_sq₀ hleft_nonneg hright_pos.le).mp hsquare_lt
      dsimp [q]
      refine (div_lt_iff₀ hs_plus_x_pos).2 ?_
      nlinarith
    have harctan_lt_piA : Real.arctan q < Real.pi * A := by
      have hpA_lt_piA : p * A < Real.pi * A :=
        mul_lt_mul_of_pos_right hp_lt_pi hA_pos
      exact harctan_le.trans_lt (hratio_lt.trans hpA_lt_piA)
    have harccos_neg : Real.arccos (-x) = Real.pi / 2 + Real.arcsin x := by
      rw [Real.arccos, Real.arcsin_neg]
      ring
    have hcentral :
        ((87856 : ℝ) / 100000) * ((1 + x) / 2) < Real.arccos (-x) / Real.pi := by
      rw [harccos_neg, harcsin]
      have hpi_pos := Real.pi_pos
      dsimp [A] at harctan_lt_piA
      refine (lt_div_iff₀ hpi_pos).2 ?_
      nlinarith
    simpa [x, sub_eq_add_neg] using hcentral
  · exact gwArccosFarLeftIntervalStrictBaseBound ht (by simpa [x] using lt_of_not_ge hx_central)

/-- The textbook constant `0.87856` already satisfies the scalar
Goemans-Williamson inequality pointwise on `[-1, 1)`. -/
-- At `t = 1`, the two sides of the underlying non-strict inequality are zero.
private lemma gwArccosStrictBaseBound :
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, t ≠ 1 →
      ((87856 : ℝ) / 100000) * ((1 - t) / 2) <
        Real.arccos t / Real.pi := by
  intro t ht ht_ne_one
  by_cases ht_nonneg : 0 ≤ t
  · have hθ : Real.arccos t ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
      constructor
      · exact Real.arccos_nonneg t
      · exact (Real.arccos_le_pi_div_two).2 ht_nonneg
    have hcos :
        1 - 2 * Real.arccos t / Real.pi ≤ t := by
      -- On the nonnegative half-interval, the basic cosine chord already gives coefficient `1`.
      simpa [Real.cos_arccos ht.1 ht.2] using
        (cos_ge_one_sub_two_mul_div_pi (θ := Real.arccos t) hθ)
    have hgap_le : (1 - t) / 2 ≤ Real.arccos t / Real.pi := by
      have hstep : 1 - t ≤ 2 * (Real.arccos t / Real.pi) := by
        have htmp := sub_le_sub_left hcos 1
        simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
          div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using htmp
      exact (div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).2
        (by simpa [two_mul, mul_comm, mul_left_comm, mul_assoc] using hstep)
    have hgap_pos : 0 < (1 - t) / 2 := by
      have ht_lt_one : t < 1 := lt_of_le_of_ne ht.2 ht_ne_one
      nlinarith
    have hconst : ((87856 : ℝ) / 100000) < 1 := by norm_num
    calc
      ((87856 : ℝ) / 100000) * ((1 - t) / 2) < (1 : ℝ) * ((1 - t) / 2) := by
        simpa using mul_lt_mul_of_pos_right hconst hgap_pos
      _ = (1 - t) / 2 := by ring
      _ ≤ Real.arccos t / Real.pi := hgap_le
  · have ht_mid_or_left :
        t ∈ Set.Icc (-1 : ℝ) (-(1 : ℝ) / 2) ∨
          t ∈ Set.Icc (-(1 : ℝ) / 2) 0 := by
      by_cases ht_left : t ≤ -(1 : ℝ) / 2
      · exact Or.inl ⟨ht.1, ht_left⟩
      · exact Or.inr ⟨by linarith, by linarith⟩
    rcases ht_mid_or_left with ht_left | ht_mid
    · exact gwArccosLeftIntervalStrictBaseBound ht_left
    · exact gwArccosMiddleNegativeStrictBaseBound ht_mid

/-- On the whole interval `[-1, 1]`, the normalized arccosine dominates the gap
`(1 - t) / 2` multiplied by a uniform coefficient strictly larger than `0.87856`. -/
lemma exists_pos_arccos_margin :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ t ∈ Set.Icc (-1 : ℝ) 1,
        (((87856 : ℝ) / 100000) + ε) * ((1 - t) / 2) ≤
          Real.arccos t / Real.pi := by
  let gap : ℝ → ℝ := fun t ↦
    Real.arccos t / Real.pi -
      ((87856 : ℝ) / 100000) * ((1 - t) / 2)
  have hgap_cont : ContinuousOn gap (Set.Icc (-1 : ℝ) 0) := by
    -- The left-half compactness argument only needs continuity of the scalar gap function.
    have hbase : Continuous fun t : ℝ =>
        ((87856 : ℝ) / 100000) * ((1 - t) / 2) := by
      exact continuous_const.mul ((continuous_const.sub continuous_id).div_const (2 : ℝ))
    exact ((Real.continuous_arccos.div_const Real.pi).sub hbase).continuousOn
  obtain ⟨t₀, ht₀, hmin⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-1 : ℝ) 0)).exists_isMinOn
      ⟨0, by norm_num, by norm_num⟩ hgap_cont
  have hgap_min_pos : 0 < gap t₀ := by
    -- The compact minimum is positive because the strict left-half bound already holds everywhere.
    have ht₀_ne_one : t₀ ≠ 1 := by
      linarith [ht₀.2]
    have hstrict := gwArccosStrictBaseBound t₀ ⟨ht₀.1, by linarith [ht₀.2]⟩ ht₀_ne_one
    simpa [gap] using hstrict
  let ε : ℝ := min (gap t₀) (1 - (87856 : ℝ) / 100000)
  have hε_pos : 0 < ε := by
    have hconst : 0 < 1 - (87856 : ℝ) / 100000 := by norm_num
    exact lt_min hgap_min_pos hconst
  refine ⟨ε, ?_, ?_⟩
  · exact hε_pos
  · intro t ht
    by_cases ht_nonneg : 0 ≤ t
    · have hgap_le : (1 - t) / 2 ≤ Real.arccos t / Real.pi := by
        have hθ : Real.arccos t ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
          constructor
          · exact Real.arccos_nonneg t
          · exact (Real.arccos_le_pi_div_two).2 ht_nonneg
        have hcos :
            1 - 2 * Real.arccos t / Real.pi ≤ t := by
          -- The nonnegative interval keeps the stronger coefficient `1`.
          simpa [Real.cos_arccos ht.1 ht.2] using
            (cos_ge_one_sub_two_mul_div_pi (θ := Real.arccos t) hθ)
        have hstep : 1 - t ≤ 2 * (Real.arccos t / Real.pi) := by
          have htmp := sub_le_sub_left hcos 1
          simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc,
            div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using htmp
        exact (div_le_iff₀ (show (0 : ℝ) < 2 by norm_num)).2
          (by simpa [two_mul, mul_comm, mul_left_comm, mul_assoc] using hstep)
      have hε_le : ε ≤ 1 - (87856 : ℝ) / 100000 := min_le_right _ _
      have hcoeff_le : (87856 : ℝ) / 100000 + ε ≤ 1 := by
        linarith
      have hgap_nonneg : 0 ≤ (1 - t) / 2 := by
        nlinarith [ht.2]
      calc
        (((87856 : ℝ) / 100000) + ε) * ((1 - t) / 2) ≤
            (1 : ℝ) * ((1 - t) / 2) := by
          exact mul_le_mul_of_nonneg_right hcoeff_le hgap_nonneg
        _ = (1 - t) / 2 := by ring
        _ ≤ Real.arccos t / Real.pi := hgap_le
    · have ht_left : t ∈ Set.Icc (-1 : ℝ) 0 := ⟨ht.1, by linarith⟩
      have hmin_le : gap t₀ ≤ gap t := isMinOn_iff.mp hmin t ht_left
      have hε_le_gap : ε ≤ gap t := le_trans (min_le_left _ _) hmin_le
      have hgap_nonneg : 0 ≤ (1 - t) / 2 := by
        nlinarith
      have hgap_le_one : (1 - t) / 2 ≤ 1 := by
        nlinarith [ht_left.1, ht_left.2]
      have hε_mul :
          ε * ((1 - t) / 2) ≤ gap t := by
        calc
          ε * ((1 - t) / 2) ≤ ε * 1 := by
            exact mul_le_mul_of_nonneg_left hgap_le_one hε_pos.le
          _ = ε := by ring
          _ ≤ gap t := hε_le_gap
      have hmain :
          (((87856 : ℝ) / 100000) + ε) * ((1 - t) / 2) ≤
            Real.arccos t / Real.pi := by
        have hsplit :
            (((87856 : ℝ) / 100000) + ε) * ((1 - t) / 2) =
              ((87856 : ℝ) / 100000) * ((1 - t) / 2) + ε * ((1 - t) / 2) := by
          ring
        rw [hsplit]
        have hgap_def :
            ((87856 : ℝ) / 100000) * ((1 - t) / 2) + gap t =
              Real.arccos t / Real.pi := by
          simp [gap]
        linarith
      exact hmain

end Real
