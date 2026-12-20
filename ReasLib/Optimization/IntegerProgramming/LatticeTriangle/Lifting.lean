/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ziyu Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.IntegerProgramming.LatticeTriangle.Gauge
public import ReasLib.Optimization.IntegerProgramming.GomoryJohnsonLifting.Touching
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Lifting the gauge of the axis triangle

For an interior center of the axis triangle, each edge midpoint defines
a spindle by requiring the gauge values of two complementary directions
to sum to one. The three spindles make up the lifting region. Its integer
translates cover the plane, as can be checked on a half-open unit square.

The covering property gives a unique minimal lifting of the gauge.
It is the trivial lifting obtained by minimizing the gauge over integer
translates, and the minimum is attained at a translate in the lifting
region.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming* (2014), Section 6.3.4.
-/

open scoped Matrix

public section

namespace ReasLib.Optimization.IntegerProgramming.LatticeTriangle

/-- The spindle at the boundary lattice point `boundaryPoint i` for center `f`. -/
@[expose] def spindle
    (f : Fin 2 → ℝ) (i : Fin 3) : Set (Fin 2 → ℝ) :=
  {r : Fin 2 → ℝ |
    cutGauge f r +
        cutGauge f (boundaryPoint i - f - r) =
      1}

/-- Membership in `spindle f i` is exactly the displayed spindle equality
for the boundary point `z_i`. -/
theorem mem_spindle_iff
    {f r : Fin 2 → ℝ} {i : Fin 3} :
    r ∈ spindle f i ↔
      cutGauge f r +
          cutGauge f (boundaryPoint i - f - r) =
        1 :=
  Iff.rfl

/-- The union of the three spindles at the boundary lattice points for center `f`. -/
@[expose] def liftingRegion
    (f : Fin 2 → ℝ) : Set (Fin 2 → ℝ) :=
  {r : Fin 2 → ℝ | ∃ i : Fin 3, r ∈ spindle f i}

/-- Membership in `liftingRegion f` means membership in one of the three spindle
regions attached to the boundary lattice points. -/
theorem mem_liftingRegion_iff
    {f r : Fin 2 → ℝ} :
    r ∈ liftingRegion f ↔
      ∃ i : Fin 3, r ∈ spindle f i :=
  Iff.rfl

/-- Membership in each spindle is equivalent to its four explicit facet-coordinate bounds. -/
lemma mem_spindle_iff_facetBounds
    {f r : Fin 2 → ℝ} (hf : f ∈ interior axisTriangle) (i : Fin 3) :
    r ∈ spindle f i ↔
      match i.1 with
      | 0 =>
          0 ≤ f 1 * r 0 - f 0 * r 1 ∧
            f 1 * r 0 - f 0 * r 1 ≤ f 1 ∧
              -f 1 ≤ f 1 * r 0 + (2 - f 0) * r 1 ∧
                f 1 * r 0 + (2 - f 0) * r 1 ≤ 0
      | 1 =>
          -f 0 ≤ f 1 * r 0 - f 0 * r 1 ∧
            f 1 * r 0 - f 0 * r 1 ≤ 0 ∧
              -f 0 ≤ (2 - f 1) * r 0 + f 0 * r 1 ∧
                (2 - f 1) * r 0 + f 0 * r 1 ≤ 0
      | _ =>
          0 ≤ f 1 * r 0 + (2 - f 0) * r 1 ∧
            f 1 * r 0 + (2 - f 0) * r 1 ≤ 2 - (f 0 + f 1) ∧
              0 ≤ (2 - f 1) * r 0 + f 0 * r 1 ∧
                (2 - f 1) * r 0 + f 0 * r 1 ≤ 2 - (f 0 + f 1) := by
  rcases (mem_interior_axisTriangle_iff f).1 hf with ⟨hf0, hf1, hfsum⟩
  have hc : 0 < 2 - (f 0 + f 1) := by
    linarith
  fin_cases i
  · let s : (Fin 2 → ℝ) := boundaryPoint 0 - f - r
    change cutGauge f r + cutGauge f s = 1 ↔ _
    rw [cutGauge_apply hf, cutGauge_apply hf]
    have hlinear : -r 1 / f 1 + -s 1 / f 1 = 1 := by
      dsimp [s, boundaryPoint]
      norm_num [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply]
      field_simp [hf1.ne']
      ring
    constructor
    · intro hsum
      have hrLower : -r 1 / f 1 ≤ facetMax f r :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have hsLower : -s 1 / f 1 ≤ facetMax f s :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      have hrActive : facetMax f r = -r 1 / f 1 := by
        linarith
      have hsActive : facetMax f s = -s 1 / f 1 := by
        linarith
      rcases (facetMax_eq_second_iff hf r).1 hrActive with ⟨hrP, hrQ⟩
      rcases (facetMax_eq_second_iff hf s).1 hsActive with ⟨hsP, hsQ⟩
      dsimp [s, boundaryPoint] at hsP hsQ
      norm_num [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply] at hsP hsQ
      refine ⟨hrP, ?_, ?_, hrQ⟩
      · nlinarith
      · nlinarith
    · rintro ⟨hrP, hrP', hrQ', hrQ⟩
      have hrActive := (facetMax_eq_second_iff hf r).2 ⟨hrP, hrQ⟩
      have hsActive : facetMax f s = -s 1 / f 1 := by
        apply (facetMax_eq_second_iff hf s).2
        dsimp [s, boundaryPoint]
        norm_num [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply]
        constructor
        · nlinarith
        · nlinarith
      rw [hrActive, hsActive, hlinear]
  · let s : (Fin 2 → ℝ) := boundaryPoint 1 - f - r
    change cutGauge f r + cutGauge f s = 1 ↔ _
    rw [cutGauge_apply hf, cutGauge_apply hf]
    have hlinear : -r 0 / f 0 + -s 0 / f 0 = 1 := by
      dsimp [s, boundaryPoint]
      norm_num [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply]
      field_simp [hf0.ne']
      ring
    constructor
    · intro hsum
      have hrLower : -r 0 / f 0 ≤ facetMax f r :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hsLower : -s 0 / f 0 ≤ facetMax f s :=
        le_trans (le_max_left _ _) (le_max_left _ _)
      have hrActive : facetMax f r = -r 0 / f 0 := by
        linarith
      have hsActive : facetMax f s = -s 0 / f 0 := by
        linarith
      rcases (facetMax_eq_first_iff hf r).1 hrActive with ⟨hrP, hrR⟩
      rcases (facetMax_eq_first_iff hf s).1 hsActive with ⟨hsP, hsR⟩
      dsimp [s, boundaryPoint] at hsP hsR
      norm_num [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply] at hsP hsR
      refine ⟨?_, hrP, ?_, hrR⟩
      · nlinarith
      · nlinarith
    · rintro ⟨hrP', hrP, hrR', hrR⟩
      have hrActive := (facetMax_eq_first_iff hf r).2 ⟨hrP, hrR⟩
      have hsActive : facetMax f s = -s 0 / f 0 := by
        apply (facetMax_eq_first_iff hf s).2
        dsimp [s, boundaryPoint]
        norm_num [Matrix.vecHead, Matrix.vecTail, Pi.sub_apply]
        constructor
        · nlinarith
        · nlinarith
      rw [hrActive, hsActive, hlinear]
  · let s : (Fin 2 → ℝ) := boundaryPoint 2 - f - r
    change cutGauge f r + cutGauge f s = 1 ↔ _
    rw [cutGauge_apply hf, cutGauge_apply hf]
    have hlinear :
        (r 0 + r 1) / (2 - (f 0 + f 1)) +
          (s 0 + s 1) / (2 - (f 0 + f 1)) = 1 := by
      simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, s, boundaryPoint]
      field_simp [hc.ne']
      ring
    constructor
    · intro hsum
      have hrLower :
          (r 0 + r 1) / (2 - (f 0 + f 1)) ≤ facetMax f r :=
        le_max_right _ _
      have hsLower :
          (s 0 + s 1) / (2 - (f 0 + f 1)) ≤ facetMax f s :=
        le_max_right _ _
      have hrActive :
          facetMax f r = (r 0 + r 1) / (2 - (f 0 + f 1)) := by
        linarith
      have hsActive :
          facetMax f s = (s 0 + s 1) / (2 - (f 0 + f 1)) := by
        linarith
      rcases (facetMax_eq_diagonal_iff hf r).1 hrActive with ⟨hrQ, hrR⟩
      rcases (facetMax_eq_diagonal_iff hf s).1 hsActive with ⟨hsQ, hsR⟩
      simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, s, boundaryPoint] at hsQ hsR
      refine ⟨hrQ, ?_, hrR, ?_⟩
      · nlinarith
      · nlinarith
    · rintro ⟨hrQ, hrQ', hrR, hrR'⟩
      have hrActive := (facetMax_eq_diagonal_iff hf r).2 ⟨hrQ, hrR⟩
      have hsActive :
          facetMax f s = (s 0 + s 1) / (2 - (f 0 + f 1)) := by
        apply (facetMax_eq_diagonal_iff hf s).2
        simp only [Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, s, boundaryPoint]
        constructor
        · nlinarith
        · nlinarith
      rw [hrActive, hsActive, hlinear]

/-- The high-`Q`, high-`R` part of the low-`P` sector lies in one of two explicit spindle translates. -/
private lemma unitSquareTranslateOfLowPHighQHighR
    {f : Fin 2 → ℝ} (hf : f ∈ interior axisTriangle)
    {x y : ℝ} (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hP : f 1 * x - f 0 * y ≤ f 1 - f 0)
    (hQ : 2 - f 0 ≤ f 1 * x + (2 - f 0) * y)
    (hR : 2 - f 1 ≤ (2 - f 1) * x + f 0 * y) :
    ∃ w : Fin 2 → ℤ,
      (fun i : Fin 2 ↦ (![x, y] : Fin 2 → ℝ) i + (w i : ℝ)) ∈
        liftingRegion f := by
  rcases (mem_interior_axisTriangle_iff f).1 hf with ⟨hf0, hf1, hfsum⟩
  by_cases hPleft : f 1 * x - f 0 * y ≤ f 1 - 2 * f 0
  · refine ⟨![0, -2], ?_⟩
    rw [mem_liftingRegion_iff]
    refine ⟨0, (mem_spindle_iff_facetBounds hf 0).2 ?_⟩
    norm_num [Matrix.vecHead, Matrix.vecTail]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals ring_nf
    all_goals nlinarith [mul_nonneg hf0.le hy0, mul_nonneg hf1.le hy0,
      mul_nonneg hf0.le (sub_nonneg.mpr hx1.le),
      mul_nonneg hf1.le (sub_nonneg.mpr hy1.le)]
  · have hPleft' : f 1 - 2 * f 0 < f 1 * x - f 0 * y := lt_of_not_ge hPleft
    refine ⟨![-1, -1], ?_⟩
    rw [mem_liftingRegion_iff]
    refine ⟨1, (mem_spindle_iff_facetBounds hf 1).2 ?_⟩
    norm_num [Matrix.vecHead, Matrix.vecTail]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals ring_nf
    all_goals nlinarith [mul_nonneg hf0.le hy0, mul_nonneg hf1.le hy0,
      mul_nonneg hf0.le (sub_nonneg.mpr hx1.le),
      mul_nonneg hf1.le (sub_nonneg.mpr hy1.le)]

/-- The high-`Q`, low-`R` part of the low-`P` sector lies in one of two explicit spindle translates. -/
private lemma unitSquareTranslateOfLowPHighQLowR
    {f : Fin 2 → ℝ} (hf : f ∈ interior axisTriangle)
    {x y : ℝ} (hy1 : y < 1)
    (hP : f 1 * x - f 0 * y ≤ f 1 - f 0)
    (hQ : 2 - f 0 ≤ f 1 * x + (2 - f 0) * y)
    (hR : (2 - f 1) * x + f 0 * y < 2 - f 1) :
    ∃ w : Fin 2 → ℤ,
      (fun i : Fin 2 ↦ (![x, y] : Fin 2 → ℝ) i + (w i : ℝ)) ∈
        liftingRegion f := by
  rcases (mem_interior_axisTriangle_iff f).1 hf with ⟨hf0, hf1, hfsum⟩
  let c : ℝ := 2 - (f 0 + f 1)
  by_cases hQtop : 2 - f 0 + c ≤ f 1 * x + (2 - f 0) * y
  · refine ⟨![0, -2], ?_⟩
    rw [mem_liftingRegion_iff]
    refine ⟨0, (mem_spindle_iff_facetBounds hf 0).2 ?_⟩
    norm_num [Matrix.vecHead, Matrix.vecTail]
    dsimp [c] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals ring_nf
    all_goals nlinarith [mul_nonneg hf1.le (sub_nonneg.mpr hy1.le)]
  · have hQtop' : f 1 * x + (2 - f 0) * y < 2 - f 0 + c := lt_of_not_ge hQtop
    refine ⟨![0, -1], ?_⟩
    rw [mem_liftingRegion_iff]
    refine ⟨2, (mem_spindle_iff_facetBounds hf 2).2 ?_⟩
    norm_num [Matrix.vecHead, Matrix.vecTail]
    dsimp [c] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals ring_nf
    all_goals nlinarith [mul_nonneg hf1.le (sub_nonneg.mpr hy1.le)]

/-- The low-`Q` part of the low-`P` sector lies in one of two explicit spindle translates. -/
private lemma unitSquareTranslateOfLowPLowQ
    {f : Fin 2 → ℝ} (hf : f ∈ interior axisTriangle)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hP : f 1 * x - f 0 * y ≤ f 1 - f 0)
    (hQ : f 1 * x + (2 - f 0) * y < 2 - f 0) :
    ∃ w : Fin 2 → ℤ,
      (fun i : Fin 2 ↦ (![x, y] : Fin 2 → ℝ) i + (w i : ℝ)) ∈
        liftingRegion f := by
  rcases (mem_interior_axisTriangle_iff f).1 hf with ⟨hf0, hf1, hfsum⟩
  let c : ℝ := 2 - (f 0 + f 1)
  by_cases hQmiddle : c ≤ f 1 * x + (2 - f 0) * y
  · refine ⟨![0, -1], ?_⟩
    rw [mem_liftingRegion_iff]
    refine ⟨0, (mem_spindle_iff_facetBounds hf 0).2 ?_⟩
    norm_num [Matrix.vecHead, Matrix.vecTail]
    dsimp [c] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals ring_nf
    all_goals nlinarith [mul_nonneg hf0.le hx0, mul_nonneg hf0.le hy0,
      mul_nonneg hf1.le hx0, mul_nonneg hf1.le hy0,
      mul_nonneg hf0.le (sub_nonneg.mpr hx1.le),
      mul_nonneg hf1.le (sub_nonneg.mpr hy1.le)]
  · have hQmiddle' : f 1 * x + (2 - f 0) * y < c := lt_of_not_ge hQmiddle
    refine ⟨![0, 0], ?_⟩
    rw [mem_liftingRegion_iff]
    refine ⟨2, (mem_spindle_iff_facetBounds hf 2).2 ?_⟩
    norm_num [Matrix.vecHead, Matrix.vecTail]
    dsimp [c] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals ring_nf
    all_goals nlinarith [mul_nonneg hf0.le hx0, mul_nonneg hf0.le hy0,
      mul_nonneg hf1.le hx0, mul_nonneg hf1.le hy0,
      mul_nonneg hf0.le (sub_nonneg.mpr hx1.le),
      mul_nonneg hf1.le (sub_nonneg.mpr hy1.le)]

/-- The far-right part of the high-`P`, high-`R` sector lies in one of two spindle translates. -/
private lemma unitSquareTranslateOfHighPHighRRight
    {f : Fin 2 → ℝ} (hf : f ∈ interior axisTriangle)
    {x y : ℝ} (hx1 : x < 1)
    (hP : f 1 - f 0 < f 1 * x - f 0 * y)
    (hR : 2 - f 1 ≤ (2 - f 1) * x + f 0 * y)
    (hPright : 2 * f 1 - f 0 ≤ f 1 * x - f 0 * y) :
    ∃ w : Fin 2 → ℤ,
      (fun i : Fin 2 ↦ (![x, y] : Fin 2 → ℝ) i + (w i : ℝ)) ∈
        liftingRegion f := by
  rcases (mem_interior_axisTriangle_iff f).1 hf with ⟨hf0, hf1, hfsum⟩
  let c : ℝ := 2 - (f 0 + f 1)
  by_cases hRtop : (2 - f 1) * x + f 0 * y ≤ 2 - f 1 + c
  · refine ⟨![-1, 0], ?_⟩
    rw [mem_liftingRegion_iff]
    refine ⟨2, (mem_spindle_iff_facetBounds hf 2).2 ?_⟩
    norm_num [Matrix.vecHead, Matrix.vecTail]
    dsimp [c] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals ring_nf
    all_goals nlinarith [mul_nonneg hf0.le (sub_nonneg.mpr hx1.le)]
  · have hRtop' : 2 - f 1 + c < (2 - f 1) * x + f 0 * y := lt_of_not_ge hRtop
    refine ⟨![-2, 0], ?_⟩
    rw [mem_liftingRegion_iff]
    refine ⟨1, (mem_spindle_iff_facetBounds hf 1).2 ?_⟩
    norm_num [Matrix.vecHead, Matrix.vecTail]
    dsimp [c] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals ring_nf
    all_goals nlinarith [mul_nonneg hf0.le (sub_nonneg.mpr hx1.le)]

/-- The middle part of the high-`P`, high-`R` sector lies in one of two spindle translates. -/
private lemma unitSquareTranslateOfHighPHighRMiddle
    {f : Fin 2 → ℝ} (hf : f ∈ interior axisTriangle)
    {x y : ℝ} (hx1 : x < 1) (hy1 : y < 1)
    (hP : f 1 - f 0 < f 1 * x - f 0 * y)
    (hR : 2 - f 1 ≤ (2 - f 1) * x + f 0 * y)
    (hPright : f 1 * x - f 0 * y < 2 * f 1 - f 0) :
    ∃ w : Fin 2 → ℤ,
      (fun i : Fin 2 ↦ (![x, y] : Fin 2 → ℝ) i + (w i : ℝ)) ∈
        liftingRegion f := by
  rcases (mem_interior_axisTriangle_iff f).1 hf with ⟨hf0, hf1, hfsum⟩
  by_cases hQmiddle : f 1 * x + (2 - f 0) * y ≤ 2 - f 0
  · refine ⟨![-1, 0], ?_⟩
    rw [mem_liftingRegion_iff]
    refine ⟨2, (mem_spindle_iff_facetBounds hf 2).2 ?_⟩
    norm_num [Matrix.vecHead, Matrix.vecTail]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals ring_nf
    all_goals nlinarith [mul_nonneg hf0.le (sub_nonneg.mpr hx1.le),
      mul_nonneg hf1.le (sub_nonneg.mpr hy1.le)]
  · have hQmiddle' : 2 - f 0 < f 1 * x + (2 - f 0) * y := lt_of_not_ge hQmiddle
    refine ⟨![-1, -1], ?_⟩
    rw [mem_liftingRegion_iff]
    refine ⟨0, (mem_spindle_iff_facetBounds hf 0).2 ?_⟩
    norm_num [Matrix.vecHead, Matrix.vecTail]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals ring_nf
    all_goals nlinarith [mul_nonneg hf0.le (sub_nonneg.mpr hx1.le),
      mul_nonneg hf1.le (sub_nonneg.mpr hy1.le)]

/-- The low-`R` part of the high-`P` sector lies in one of two explicit spindle translates. -/
private lemma unitSquareTranslateOfHighPLowR
    {f : Fin 2 → ℝ} (hf : f ∈ interior axisTriangle)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hP : f 1 - f 0 < f 1 * x - f 0 * y)
    (hR : (2 - f 1) * x + f 0 * y < 2 - f 1) :
    ∃ w : Fin 2 → ℤ,
      (fun i : Fin 2 ↦ (![x, y] : Fin 2 → ℝ) i + (w i : ℝ)) ∈
        liftingRegion f := by
  rcases (mem_interior_axisTriangle_iff f).1 hf with ⟨hf0, hf1, hfsum⟩
  let c : ℝ := 2 - (f 0 + f 1)
  by_cases hRmiddle : c ≤ (2 - f 1) * x + f 0 * y
  · refine ⟨![-1, 0], ?_⟩
    rw [mem_liftingRegion_iff]
    refine ⟨1, (mem_spindle_iff_facetBounds hf 1).2 ?_⟩
    norm_num [Matrix.vecHead, Matrix.vecTail]
    dsimp [c] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals ring_nf
    all_goals nlinarith [mul_nonneg hf0.le hx0, mul_nonneg hf0.le hy0,
      mul_nonneg hf1.le hx0, mul_nonneg hf1.le hy0,
      mul_nonneg hf0.le (sub_nonneg.mpr hx1.le),
      mul_nonneg hf1.le (sub_nonneg.mpr hy1.le)]
  · have hRmiddle' : (2 - f 1) * x + f 0 * y < c := lt_of_not_ge hRmiddle
    refine ⟨![0, 0], ?_⟩
    rw [mem_liftingRegion_iff]
    refine ⟨2, (mem_spindle_iff_facetBounds hf 2).2 ?_⟩
    norm_num [Matrix.vecHead, Matrix.vecTail]
    dsimp [c] at *
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals ring_nf
    all_goals nlinarith [mul_nonneg hf0.le hx0, mul_nonneg hf0.le hy0,
      mul_nonneg hf1.le hx0, mul_nonneg hf1.le hy0,
      mul_nonneg hf0.le (sub_nonneg.mpr hx1.le),
      mul_nonneg hf1.le (sub_nonneg.mpr hy1.le)]

/-- Every point of the half-open unit square has an integer translate in one of the three spindles. -/
private lemma unitSquare_has_translate_in_liftingRegion
    {f : Fin 2 → ℝ} (hf : f ∈ interior axisTriangle)
    {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∃ w : Fin 2 → ℤ,
      (fun i : Fin 2 ↦ (![x, y] : Fin 2 → ℝ) i + (w i : ℝ)) ∈
        liftingRegion f := by
  let P : ℝ := f 1 * x - f 0 * y
  let Q : ℝ := f 1 * x + (2 - f 0) * y
  let R : ℝ := (2 - f 1) * x + f 0 * y
  -- The following facet-coordinate case split is a fundamental-domain decomposition.
  by_cases hP : P ≤ f 1 - f 0
  · by_cases hQhigh : 2 - f 0 ≤ Q
    · by_cases hRhigh : 2 - f 1 ≤ R
      · exact unitSquareTranslateOfLowPHighQHighR
          hf hx1 hy0 hy1 hP hQhigh hRhigh
      · have hRhigh' : R < 2 - f 1 := lt_of_not_ge hRhigh
        exact unitSquareTranslateOfLowPHighQLowR
          hf hy1 hP hQhigh hRhigh'
    · have hQhigh' : Q < 2 - f 0 := lt_of_not_ge hQhigh
      exact unitSquareTranslateOfLowPLowQ
        hf hx0 hx1 hy0 hy1 hP hQhigh'
  · have hP' : f 1 - f 0 < P := lt_of_not_ge hP
    by_cases hRhigh : 2 - f 1 ≤ R
    · by_cases hPright : 2 * f 1 - f 0 ≤ P
      · exact unitSquareTranslateOfHighPHighRRight
          hf hx1 hP' hRhigh hPright
      · have hPright' : P < 2 * f 1 - f 0 := lt_of_not_ge hPright
        exact unitSquareTranslateOfHighPHighRMiddle
          hf hx1 hy1 hP' hRhigh hPright'
    · have hRhigh' : R < 2 - f 1 := lt_of_not_ge hRhigh
      exact unitSquareTranslateOfHighPLowR
        hf hx0 hx1 hy0 hy1 hP' hRhigh'

/-- The integer translates of the lifting region
`R = R(z₁) ∪ R(z₂) ∪ R(z₃)` cover the whole plane. -/
theorem liftingRegion_covers
    {f : Fin 2 → ℝ}
    (hf : f ∈ interior axisTriangle)
    (r : Fin 2 → ℝ) :
    ∃ w : Fin 2 → ℤ, (fun i : Fin 2 ↦ r i + (w i : ℝ)) ∈ liftingRegion f := by
    let m : ℤ := ⌊r 0⌋
    let n : ℤ := ⌊r 1⌋
    let x : ℝ := r 0 - (m : ℝ)
    let y : ℝ := r 1 - (n : ℝ)
    have hx0 : 0 ≤ x := by
      dsimp [x, m]
      exact sub_nonneg.mpr (Int.floor_le (r 0))
    have hx1 : x < 1 := by
      have h := Int.lt_floor_add_one (r 0)
      change r 0 < (m : ℝ) + 1 at h
      dsimp [x]
      linarith
    have hy0 : 0 ≤ y := by
      dsimp [y, n]
      exact sub_nonneg.mpr (Int.floor_le (r 1))
    have hy1 : y < 1 := by
      have h := Int.lt_floor_add_one (r 1)
      change r 1 < (n : ℝ) + 1 at h
      dsimp [y]
      linarith
    obtain ⟨v, hv⟩ :=
      unitSquare_has_translate_in_liftingRegion hf hx0 hx1 hy0 hy1
    let w : (Fin 2 → ℤ) := v - ![m, n]
    refine ⟨w, ?_⟩
    have htranslate :
        (fun i : Fin 2 ↦ r i + (w i : ℝ)) =
          (fun i : Fin 2 ↦ (![x, y] : Fin 2 → ℝ) i + (v i : ℝ)) := by
      -- Removing the coordinatewise floors and then adding `v` gives the same translated point.
      ext i
      fin_cases i
      · norm_num [w, x, m, Matrix.vecHead, Matrix.vecTail, Pi.sub_apply]
        rw [Int.fract]
        ring
      · norm_num [w, y, n, Matrix.vecHead, Matrix.vecTail, Pi.sub_apply]
        rw [Int.fract]
        ring
    rw [htranslate]
    exact hv

/-- Because the lifting region covers `ℝ²` modulo integer translations, the
trivial lifting of `cutGauge f` is minimal at each interior center `f`. -/
theorem trivialLifting_isMinimal
    {f : Fin 2 → ℝ}
    (hf : f ∈ interior axisTriangle) :
    IsMinimalLiftingOf f (trivial_lifting (cutGauge f)) (cutGauge f) := by
  apply trivial_lifting_isMinimal_of_covering_touch f (cutGauge f)
    (cutGauge_isMinimalValid hf).toIsValidFunctionForContinuousInfiniteRelaxation
  intro r
  obtain ⟨w, hwRegion⟩ := liftingRegion_covers hf r
  obtain ⟨i, hi⟩ := mem_liftingRegion_iff.mp hwRegion
  refine ⟨w, boundaryIntegerPoint i, ?_⟩
  have hcast :
      (fun j ↦ ((boundaryIntegerPoint i) j : ℝ)) = boundaryPoint i :=
    cast_boundaryIntegerPoint i
  rw [hcast]
  exact mem_spindle_iff.mp hi

/-- At an interior center, the trivial lifting of the shifted axis triangle gauge is minimal. -/
instance instTrivialLiftingIsMinimal
    {f : Fin 2 → ℝ} [Fact (f ∈ interior axisTriangle)] :
    IsMinimalLiftingOf f (trivial_lifting (cutGauge f)) (cutGauge f) :=
  trivialLifting_isMinimal
    ‹Fact (f ∈ interior axisTriangle)›.out

/-- For any interior center `f`, every minimal lifting of `cutGauge f` equals its trivial lifting. -/
theorem eq_trivialLifting_of_isMinimal
    {f : Fin 2 → ℝ}
    (hf : f ∈ interior axisTriangle)
    {π : (Fin 2 → ℝ) → ℝ}
    (hπ : IsMinimalLiftingOf f π (cutGauge f)) :
    π = trivial_lifting (cutGauge f) := by
  -- Minimality of the trivial lifting upgrades the universal pointwise bound to equality.
  exact (trivialLifting_isMinimal hf).eq_of_le
    hπ.toIsValidGomoryJohnsonPair
    (minimal_lifting_le_trivial_lifting f (cutGauge f) π hπ)

/-- At an interior center `f`, each `r` admits an integer translate in the lifting region
that attains the infimum defining the trivial lifting of `cutGauge f`. -/
theorem exists_translate_attaining_trivialLifting
    {f : Fin 2 → ℝ}
    (hf : f ∈ interior axisTriangle)
    (r : Fin 2 → ℝ) :
    ∃ wbar : Fin 2 → ℤ,
      (fun i : Fin 2 ↦ r i + (wbar i : ℝ)) ∈ liftingRegion f ∧
        trivial_lifting (cutGauge f) r =
          cutGauge f (fun i : Fin 2 ↦ r i + (wbar i : ℝ)) := by
  obtain ⟨w, hwRegion⟩ := liftingRegion_covers hf r
  refine ⟨w, hwRegion, ?_⟩
  rcases (mem_liftingRegion_iff).1 hwRegion with ⟨i, hi⟩
  have hcast :
      (fun j ↦ ((boundaryIntegerPoint i) j : ℝ)) =
        boundaryPoint i := by
    simpa [Function.comp_def] using cast_boundaryIntegerPoint i
  have htouch :
      cutGauge f (fun j ↦ r j + (w j : ℝ)) +
          cutGauge f
            ((fun j ↦ ((boundaryIntegerPoint i) j : ℝ)) - f -
              (fun j ↦ r j + (w j : ℝ))) = 1 := by
    -- The chosen spindle supplies the touching equation for its boundary lattice point.
    rw [hcast]
    exact mem_spindle_iff.mp hi
  have htrivialUpper :
      trivial_lifting (cutGauge f) r ≤
        cutGauge f (fun j ↦ r j + (w j : ℝ)) :=
    trivial_lifting_le_translate
      (continuousValidFunctionNonnegative
        (cutGauge_isMinimalValid hf).toIsValidFunctionForContinuousInfiniteRelaxation) r w
  have hpsiUpper :
      cutGauge f (fun j ↦ r j + (w j : ℝ)) ≤
        trivial_lifting (cutGauge f) r :=
    (trivialLifting_isMinimal hf).toIsValidGomoryJohnsonPair.le_of_integerTranslate_touching
      r w (boundaryIntegerPoint i) htouch
  -- The infimum bound and mixed-validity bound meet at the selected translate.
  exact le_antisymm htrivialUpper hpsiUpper

end ReasLib.Optimization.IntegerProgramming.LatticeTriangle
