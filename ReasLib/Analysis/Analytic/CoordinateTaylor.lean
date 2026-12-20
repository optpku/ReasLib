/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.Analytic.Multiindex
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Taylor expansion in one coordinate

Fixing all but one coordinate of a real multiindex power series gives a
one-variable series by grouping terms of the same degree in that coordinate.
With the absolute summability bound on the original coefficients, the grouped
series satisfies the same radius bound, and its coefficients are the iterated
derivatives of the slice at zero divided by factorials.

Under the summability hypothesis on the shifted coefficients, truncation at
degree `d` gives a Taylor polynomial of degrees below `d` plus the chosen
coordinate to the power `d` times an analytic remainder. This identity also
holds where the chosen coordinate is zero.
-/

public section

open scoped BigOperators NNReal ENNReal Topology

namespace ReasLib.MultiindexSeries

/-- Truncating a convergent multiindex series along one
coordinate leaves that coordinate's prescribed power times an analytic tail.
The displayed identity also holds on the coordinate's zero face. -/
lemma exists_coordinate_taylor_tail {I : Type*} [Fintype I] [DecidableEq I] {radius : I → ℝ}
    (hRadius : ∀ i, 0 < radius i) (coeff : (I → ℕ) → ℝ) (axis : I) (degree : ℕ)
    (hShift : Summable fun m : I → ℕ ↦ |coeff (m + (Pi.single axis degree : I → ℕ))| *
      ∏ i, radius i ^ m i) :
    ∃ tail : (I → ℝ) → ℝ,
      AnalyticOnNhd ℝ tail {x | ∀ i, |x i| < radius i} ∧
      tail 0 = coeff (Pi.single axis degree) ∧
      ∀ x, (∀ i, |x i| < radius i) →
        (∑' m, {m : I → ℕ | degree ≤ m axis}.indicator coeff m * ∏ i, x i ^ m i) =
          x axis ^ degree * tail x := by
  let shift : I → ℕ := Pi.single axis degree
  let support := {m : I → ℕ | degree ≤ m axis}
  let tail (x : I → ℝ) := ∑' m, coeff (m + shift) * ∏ i, x i ^ m i
  -- The truncation region is exactly one translated orthant.
  have hCover : ∀ m ∈ support, shift ≤ m := by
    intro m hm i
    by_cases hi : i = axis
    · subst i
      simp only [shift, Pi.single_eq_same]
      exact hm
    · simp only [shift, Pi.single_eq_of_ne hi, Nat.zero_le]
  have hMember (m : I → ℕ) : m + shift ∈ support := by
    simp only [support, Set.mem_ofPred_eq, Pi.add_apply, shift, Pi.single_eq_same]
    exact Nat.le_add_left _ _
  refine ⟨tail, analyticOnNhd_of_summable hRadius _ hShift, ?_, ?_⟩
  · -- At zero, every index except the shifted constant term vanishes.
    unfold tail
    rw [tsum_eq_single (0 : I → ℕ)]
    · simp only [zero_add, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, shift]
    · intro m hm
      obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := not_forall.mp (fun h ↦ hm (funext h))
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), mul_zero]
  intro x hx
  -- The lone orthant monomial consists of just the distinguished power.
  have hProduct : (∏ i, x i ^ shift i) = x axis ^ degree := by
    rw [Finset.prod_eq_single axis]
    · simp only [shift, Pi.single_eq_same]
    · intro i _ hi
      simp only [shift, Pi.single_eq_of_ne hi, pow_zero]
    · exact fun h ↦ (h (Finset.mem_univ axis)).elim
  have hEval : Summable fun m ↦ support.indicator coeff (m + shift) * ∏ i, x i ^ m i := by
    simpa only [Set.indicator_of_mem (hMember _)] using
      (summable_norm_eval (fun i ↦ (hx i).le) hShift).of_norm
  simpa only [hProduct, Set.indicator_of_mem (hMember _), tail] using
    (hasSum_orthant_factor coeff shift support hCover x hEval).tsum_eq

end ReasLib.MultiindexSeries

namespace ReasLib

/-- The coefficients of a convergent scalar series
agree with the divided derivatives of any germ represented by that series. -/
lemma scalar_series_coeff_eq_iteratedDeriv_div_factorial {f : ℝ → ℝ} {coeff : ℕ → ℝ} {radius : ℝ≥0}
    (hRadius : 0 < radius) (hSum : Summable fun i ↦ |coeff i| * (radius : ℝ) ^ i)
    (hEval : f =ᶠ[nhds 0] fun t ↦ ∑' i, coeff i * t ^ i) (degree : ℕ) :
    coeff degree = iteratedDeriv degree f 0 / (degree.factorial : ℝ) := by
  let series := FormalMultilinearSeries.ofScalars ℝ coeff
  have hLe : (radius : ℝ≥0∞) ≤ series.radius := by
    refine series.le_radius_of_summable ?_
    simpa only [series, FormalMultilinearSeries.ofScalars_norm, Real.norm_eq_abs] using hSum
  have hPos : 0 < (radius : ℝ≥0∞) := ENNReal.coe_pos.mpr hRadius
  -- The absolutely converging formal series represents the same germ as `f`.
  have hSeries : HasFPowerSeriesAt f series 0 := by
    refine (series.hasFPowerSeriesOnBall (hPos.trans_le hLe)).hasFPowerSeriesAt.congr ?_
    filter_upwards [hEval] with t ht
    exact ((FormalMultilinearSeries.ofScalars_sum_eq coeff t).trans
      (tsum_congr fun i ↦ smul_eq_mul _ _)).trans ht.symm
  -- Uniqueness identifies the series with the derivative-based Taylor series.
  have hUnique := hSeries.eq_formalMultilinearSeries hSeries.analyticAt.hasFPowerSeriesAt
  simpa only [series, FormalMultilinearSeries.coeff_ofScalars] using
    congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p.coeff degree) hUnique

end ReasLib

namespace ReasLib.MultiindexSeries

/-- Freezing all but one coordinate groups the series
by its degree on that coordinate. Each grouped row is a divided derivative
of the resulting slice, and the grouped rows are absolutely summable at the same radius. -/
lemma coordinate_taylor_rows {I : Type*} [Fintype I] [DecidableEq I]
    {radius : ℝ≥0} (hRadius : 0 < radius) {f : (I → ℝ) → ℝ} {coeff : (I → ℕ) → ℝ}
    (hSum : Summable fun m ↦ |coeff m| * ∏ i, (radius : ℝ) ^ m i)
    (hEval : ∀ x, (∀ i, |x i| < (radius : ℝ)) → f x = ∑' m, coeff m * ∏ i, x i ^ m i)
    (axis : I) {x : I → ℝ} (hx : ∀ i, |x i| < (radius : ℝ)) :
    let slice (t : ℝ) := f (Function.update x axis t)
    let row (n : ℕ) := ∑' m : {m : I → ℕ // m axis = n},
      coeff m * ∏ i ∈ Finset.univ.erase axis, x i ^ m.val i
    (Summable fun n ↦ |row n| * (radius : ℝ) ^ n) ∧
      (∀ t : ℝ, |t| < (radius : ℝ) → slice t = ∑' n, row n * t ^ n) ∧
      ∀ n, row n = iteratedDeriv n slice 0 / (n.factorial : ℝ) := by
  intro slice row
  let key (m : I → ℕ) := m axis
  let rest (m : I → ℕ) := coeff m * ∏ i ∈ Finset.univ.erase axis, x i ^ m i
  have hTerm (t : ℝ) (m : I → ℕ) :
      coeff m * (∏ i, (Function.update x axis t) i ^ m i) = rest m * t ^ key m := by
    -- Separate the distinguished coordinate from the fixed base factors.
    rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ axis), Function.update_self,
      ← mul_assoc]
    refine congrArg (· * t ^ key m) (congrArg (coeff m * ·) (Finset.prod_congr rfl fun i hi ↦ ?_))
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have hBound (t : ℝ) (ht : |t| ≤ (radius : ℝ)) (i : I) :
      |(Function.update x axis t) i| ≤ (radius : ℝ) := by
    by_cases hi : i = axis
    · subst i
      simpa only [Function.update_self] using ht
    · simpa only [Function.update_of_ne hi] using (hx i).le
  have hAbs (t : ℝ) (ht : |t| ≤ (radius : ℝ)) : Summable fun m ↦ ‖rest m * t ^ key m‖ :=
    (summable_norm_eval (hBound t ht) hSum).congr fun m ↦ congrArg norm (hTerm t m)
  -- The original absolute majorant bounds the grouped rows.
  have hAtRadius : |(radius : ℝ)| ≤ (radius : ℝ) := (abs_of_nonneg radius.coe_nonneg).le
  have hRows : Summable fun n ↦ |row n| * (radius : ℝ) ^ n := by
    refine (summable_norm_tsum_fiber_mul key rest (fun n ↦ (radius : ℝ) ^ n)
      (hAbs radius hAtRadius)).congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg radius.coe_nonneg _)]
  have hSlice (t : ℝ) (ht : |t| < (radius : ℝ)) : slice t = ∑' n, row n * t ^ n := by
    have hInside (i : I) : |(Function.update x axis t) i| < (radius : ℝ) := by
      by_cases hi : i = axis
      · subst i
        simpa only [Function.update_self] using ht
      · simpa only [Function.update_of_ne hi] using hx i
    calc
      slice t = ∑' m, coeff m * ∏ i, (Function.update x axis t) i ^ m i := hEval _ hInside
      _ = ∑' m, rest m * t ^ key m := tsum_congr (hTerm t)
      _ = _ := (tsum_tsum_fiber_mul key rest (fun n ↦ t ^ n) (hAbs t ht.le).of_norm).symm
  -- The grouped series represents the actual two-sided slice near the origin.
  have hEventually : ∀ᶠ t : ℝ in nhds 0, |t| < (radius : ℝ) := by
    have hReal : 0 < (radius : ℝ) := NNReal.coe_pos.mpr hRadius
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hReal) hReal] with t ht
    exact abs_lt.mpr ht
  exact ⟨hRows, hSlice, fun n ↦ scalar_series_coeff_eq_iteratedDeriv_div_factorial hRadius hRows
    (hEventually.mono hSlice) n⟩

/-- At the base origin the only surviving index in a
Taylor row is the one supported on the distinguished coordinate. -/
lemma coordinate_taylor_row_zero {I : Type*} [Fintype I] [DecidableEq I]
    (coeff : (I → ℕ) → ℝ) (axis : I) (degree : ℕ) :
    (∑' m : {m : I → ℕ // m axis = degree},
      coeff m * ∏ i ∈ Finset.univ.erase axis, (0 : ℝ) ^ m.val i) = coeff (Pi.single axis degree) := by
  let pure : {m : I → ℕ // m axis = degree} :=
    ⟨Pi.single axis degree, Pi.single_eq_same (M := fun _ : I ↦ ℕ) axis degree⟩
  have hPure {i : I} (hi : i ≠ axis) : pure.val i = 0 :=
    Pi.single_eq_of_ne (M := fun _ : I ↦ ℕ) hi degree
  rw [tsum_eq_single pure]
  · -- The surviving term has degree zero on every base axis.
    have hProduct : (∏ i ∈ Finset.univ.erase axis, (0 : ℝ) ^ pure.val i) = 1 :=
      Finset.prod_eq_one fun i hi ↦
        (congrArg (fun n : ℕ ↦ (0 : ℝ) ^ n) (hPure (Finset.ne_of_mem_erase hi))).trans (pow_zero _)
    rw [hProduct, mul_one]
  · intro m hm
    -- A different index has positive degree on at least one base axis.
    have hFind : ∃ i, i ≠ axis ∧ m.val i ≠ 0 := by
      by_contra! h
      refine hm (Subtype.ext (funext fun i ↦ ?_))
      by_cases hi : i = axis
      · subst i
        exact m.property.trans pure.property.symm
      · exact (h i hi).trans (hPure hi).symm
    obtain ⟨i, hi, hDeg⟩ := hFind
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) (zero_pow hDeg), mul_zero]

/-- A summably expanded germ splits into a finite
Taylor polynomial in one coordinate and that coordinate's power times an
analytic remainder. Its lower coefficients are the actual slice derivatives. -/
lemma exists_coordinate_taylor_expansion {I : Type*} [Fintype I] [DecidableEq I]
    {radius : ℝ≥0} (hRadius : 0 < radius) {f : (I → ℝ) → ℝ} {coeff : (I → ℕ) → ℝ}
    (hSum : Summable fun m ↦ |coeff m| * ∏ i, (radius : ℝ) ^ m i)
    (hEval : ∀ x, (∀ i, |x i| < (radius : ℝ)) → f x = ∑' m, coeff m * ∏ i, x i ^ m i)
    (axis : I) (degree : ℕ)
    (hShift : Summable fun m : I → ℕ ↦ |coeff (m + (Pi.single axis degree : I → ℕ))| *
      ∏ i, (radius : ℝ) ^ m i) :
    ∃ tail : (I → ℝ) → ℝ,
      AnalyticOnNhd ℝ tail {x | ∀ i, |x i| < (radius : ℝ)} ∧
      tail 0 = iteratedDeriv degree (fun t ↦ f (Function.update 0 axis t)) 0 / (degree.factorial : ℝ) ∧
      ∀ x, (∀ i, |x i| < (radius : ℝ)) →
        f x = (∑ n ∈ Finset.range degree,
          iteratedDeriv n (fun t ↦ f (Function.update x axis t)) 0 / (n.factorial : ℝ) * x axis ^ n) +
          x axis ^ degree * tail x := by
  let mask := {m : I → ℕ | degree ≤ m axis}
  let masked := mask.indicator coeff
  let high (z : I → ℝ) := ∑' m, masked m * ∏ i, z i ^ m i
  obtain ⟨tail, hAnalytic, hOrigin, hTail⟩ := exists_coordinate_taylor_tail
    (fun _ : I ↦ NNReal.coe_pos.mpr hRadius) coeff axis degree hShift
  have hMaskSum : Summable fun m ↦ |masked m| * ∏ i, (radius : ℝ) ^ m i := by
    refine hSum.of_nonneg_of_le (fun _ ↦ mul_nonneg (abs_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg radius.coe_nonneg _)) (fun m ↦ ?_)
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ pow_nonneg radius.coe_nonneg _)
    by_cases hm : m ∈ mask
    · simp only [masked, Set.indicator_of_mem hm, le_rfl]
    · simpa only [masked, Set.indicator_of_notMem hm, abs_zero] using abs_nonneg (coeff m)
  have hZeroInside (i : I) : |(0 : I → ℝ) i| < (radius : ℝ) := by
    simpa only [Pi.zero_apply, abs_zero] using (NNReal.coe_pos.mpr hRadius)
  obtain ⟨_, _, hOriginDerivative⟩ := coordinate_taylor_rows hRadius hSum hEval axis hZeroInside
  have hCentral := (coordinate_taylor_row_zero coeff axis degree).symm.trans (hOriginDerivative degree)
  refine ⟨tail, hAnalytic, hOrigin.trans hCentral, fun x hx ↦ ?_⟩
  let row (n : ℕ) := ∑' m : {m : I → ℕ // m axis = n},
    coeff m * ∏ i ∈ Finset.univ.erase axis, x i ^ m.val i
  let highRow (n : ℕ) := ∑' m : {m : I → ℕ // m axis = n},
    masked m * ∏ i ∈ Finset.univ.erase axis, x i ^ m.val i
  obtain ⟨hRows, hSlice, hDerivative⟩ := coordinate_taylor_rows hRadius hSum hEval axis hx
  obtain ⟨_, hHighSlice, _⟩ := coordinate_taylor_rows (f := high) hRadius hMaskSum (fun _ _ ↦ rfl) axis hx
  -- The mask selects an entire row or none of it.
  have hHighRow (n : ℕ) : highRow n = if degree ≤ n then row n else 0 := by
    by_cases hn : degree ≤ n
    · rw [ite_eq_left hn]
      refine tsum_congr fun m ↦ ?_
      simp only [masked, Set.indicator_of_mem (s := mask) (m.property.symm ▸ hn : degree ≤ m.val axis)]
    · rw [ite_eq_right hn, ← tsum_zero]
      refine tsum_congr fun m ↦ ?_
      have hm : m.val ∉ mask := fun h ↦ hn (m.property ▸ (h : degree ≤ m.val axis))
      simp only [masked, Set.indicator_of_notMem hm, zero_mul]
  have hWeighted : Summable fun n ↦ row n * x axis ^ n := by
    have hBound (n : ℕ) : ‖row n * x axis ^ n‖ ≤ |row n| * (radius : ℝ) ^ n := by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hx axis).le _) (abs_nonneg _)
    exact (hRows.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hBound).of_norm
  have hPartial : (∑ n ∈ Finset.range degree, row n * x axis ^ n) +
      (∑' n, highRow n * x axis ^ n) = ∑' n, row n * x axis ^ n := by
    -- Split the numerical series into the partial sum and the complementary rows.
    rw [sum_eq_tsum_indicator]
    have hLow : Summable ((↑(Finset.range degree) : Set ℕ).indicator (fun n ↦ row n * x axis ^ n)) :=
      hWeighted.indicator _
    have hHigh : Summable fun n ↦ highRow n * x axis ^ n := by
      refine (hWeighted.indicator {n | degree ≤ n}).congr fun n ↦ ?_
      by_cases hn : degree ≤ n <;> simp only [hHighRow, Set.indicator, Set.mem_ofPred_eq, hn,
        ite_true, ite_false, zero_mul]
    rw [← hLow.tsum_add hHigh]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : degree ≤ n
    · have hNot : n ∉ (↑(Finset.range degree) : Set ℕ) := fun h ↦ (Nat.not_lt.mpr hn) (Finset.mem_range.mp h)
      simp only [Set.indicator_of_notMem hNot, hHighRow, hn, ite_true, zero_add]
    · have hMem : n ∈ (↑(Finset.range degree) : Set ℕ) := Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
      simp only [Set.indicator_of_mem hMem, hHighRow, hn, ite_false, zero_mul, add_zero]
  have hSliceAt : f x = ∑' n, row n * x axis ^ n := by
    simpa only [Function.update_eq_self] using hSlice (x axis) (hx axis)
  have hHighAt : high x = ∑' n, highRow n * x axis ^ n := by
    simpa only [Function.update_eq_self] using hHighSlice (x axis) (hx axis)
  -- Assemble the grouped polynomial and the analytic tail at the same point.
  calc
    f x = ∑' n, row n * x axis ^ n := hSliceAt
    _ = (∑ n ∈ Finset.range degree, row n * x axis ^ n) + (∑' n, highRow n * x axis ^ n) := hPartial.symm
    _ = _ := congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun n _ ↦ congrArg (· * x axis ^ n) (hDerivative n))
      (hHighAt.symm.trans (hTail x hx))

end ReasLib.MultiindexSeries
