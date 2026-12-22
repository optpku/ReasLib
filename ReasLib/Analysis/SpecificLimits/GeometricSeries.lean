/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Wanli Ma, Zaiwen Wen
Source: https://github.com/openai/math
Project repository: https://github.com/optpku/ReasLib
-/

/-
The dyadic estimate for the weight (n + 3) ^ J adapts the proofs in
lean/OAI/MathematicalPhysics/NavierStokes/Material/Scales.lean and
lean/OAI/MathematicalPhysics/RapidForcing/ScaleBounds.lean from openai/math at
adc7f1241b42e322a6451854ab7e4b4c146bf78a (Apache 2.0).
-/

module

public import ReasLib.Analysis.Normed.FunctionSeries
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Field.GeomSum
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Tactic.FieldSimp

/-!
# Real geometric series

The series of positive powers of `x` converges pointwise to `x / (1 - x)` on
`(-1, 1)`. Its errors near the right endpoint prevent uniform convergence on
the whole interval, while the bounds `r ^ n` give uniform convergence on
`[-r, r]` for `0 < r < 1`.

The module also evaluates rescaled and recentered geometric series and
binomially weighted series for higher powers of the geometric denominator.
The first-order weighted sums specialize to `x / (1 - x) ^ 2` and, with
alternating coefficients, `x / (1 + x) ^ 2`.

## References

* Terence Tao, *Analysis II*, Sections 3.5 and 4.2.
* Jiří Lebl, *Introduction to Real Analysis, Volume I*, Sections 2.6 and 6.2.
-/

@[expose] public section

namespace ReasLib

/-- A real polynomial weight preserves summability of a geometric series inside the unit disk. -/
theorem summable_polynomial_eval_mul_geometric (P : Polynomial ℝ) {r : ℝ} (hr : ‖r‖ < 1) :
    Summable (fun n : ℕ ↦ P.eval (n : ℝ) * r ^ n) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    exact (hP.add hQ).congr fun n ↦ by simp [Polynomial.eval_add, add_mul]
  | monomial k a =>
    exact ((summable_pow_mul_geometric_of_norm_lt_one k hr).mul_left a).congr
      fun n ↦ by simp [Polynomial.eval_monomial, mul_assoc]

/-- A shifted power of the index is a polynomial weight for a real geometric series. -/
theorem summable_add_pow_mul_geometric (a : ℝ) (k : ℕ) {r : ℝ} (hr : ‖r‖ < 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + a) ^ k * r ^ n) := by
  apply (summable_polynomial_eval_mul_geometric ((Polynomial.X + Polynomial.C a) ^ k) hr).congr
  intro n
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]

/-- The dyadic series with polynomial weight `(n + 3) ^ J` is summable. -/
theorem summable_add_three_pow_mul_half_pow (J : ℕ) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 3) ^ J * (1 / 2 : ℝ) ^ n) :=
  summable_add_pow_mul_geometric 3 J (r := 1 / 2) (by norm_num)

/-- The geometric series term function on `(-1,1)` given by `x ↦ x^n`. -/
def geometricSeriesTermOnIoo (n : ℕ) (x : {x : ℝ // x ∈ Set.Ioo (-1) 1}) : ℝ :=
  (x : ℝ) ^ n

/-- The geometric series sum function on `(-1,1)` given by `x ↦ x/(1-x)`. -/
noncomputable def geometricSeriesSumOnIoo (x : {x : ℝ // x ∈ Set.Ioo (-1) 1}) : ℝ :=
  (x : ℝ) / (1 - (x : ℝ))

/-- The one-based geometric partial sum at `x` is `(x - x^(N+1)) / (1-x)`. -/
lemma geometricSeriesPartialSum_closedForm
    (x : {x : ℝ // x ∈ Set.Ioo (-1) 1}) (N : ℕ) :
    seriesPartialSum geometricSeriesTermOnIoo N x =
      ((x : ℝ) - (x : ℝ) ^ (N + 1)) / (1 - (x : ℝ)) := by
  have hxne : (x : ℝ) ≠ 1 := ne_of_lt x.2.2
  have hmn : (1 : ℕ) ≤ N + 1 := Nat.succ_le_succ (Nat.zero_le N)
  have hIcc : (Finset.Icc 1 N) = Finset.Ico 1 (N + 1) := by
    ext n
    simp [Finset.mem_Icc, Finset.mem_Ico]
  simp [seriesPartialSum, geometricSeriesTermOnIoo, hIcc, geom_sum_Ico' hxne hmn, pow_one]

/-- The error of the one-based geometric partial sum has magnitude `|x^(N+1) / (1-x)|`. -/
lemma geometricSeries_dist_to_limit
    (x : {x : ℝ // x ∈ Set.Ioo (-1) 1}) (N : ℕ) :
    dist (seriesPartialSum geometricSeriesTermOnIoo N x) (geometricSeriesSumOnIoo x) =
      |(x : ℝ) ^ (N + 1) / (1 - (x : ℝ))| := by
  have hsum := geometricSeriesPartialSum_closedForm x N
  have hcalc : ((x : ℝ) - (x : ℝ) ^ (N + 1)) - (x : ℝ) = - (x : ℝ) ^ (N + 1) := by
    ring
  simp [Real.dist_eq, hsum, geometricSeriesSumOnIoo, div_sub_div_same, hcalc, neg_div, abs_neg]

/-- The one-based geometric series converges pointwise to `x/(1-x)` on the open unit interval. -/
lemma geometricSeries_pointwise :
    seriesConverges geometricSeriesTermOnIoo geometricSeriesSumOnIoo
      SeriesConvergenceMode.pointwise := by
  intro x
  have hxabs : |(x : ℝ)| < 1 := (abs_lt).2 x.2
  have hpow0 :
      Filter.Tendsto (fun n : ℕ => (x : ℝ) ^ n) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one hxabs
  have hpow :
      Filter.Tendsto (fun n : ℕ => (x : ℝ) ^ (n + 1)) Filter.atTop (nhds (0 : ℝ)) := by
    simpa using! hpow0.comp (Filter.tendsto_add_atTop_nat 1)
  have hnum :
      Filter.Tendsto (fun n : ℕ => (x : ℝ) - (x : ℝ) ^ (n + 1)) Filter.atTop
        (nhds (x : ℝ)) := by
    simpa using (tendsto_const_nhds.sub hpow)
  have hdiv :
      Filter.Tendsto
        (fun n : ℕ => ((x : ℝ) - (x : ℝ) ^ (n + 1)) / (1 - (x : ℝ))) Filter.atTop
        (nhds ((x : ℝ) / (1 - (x : ℝ)))) :=
    hnum.div_const (1 - (x : ℝ))
  simpa [geometricSeriesSumOnIoo, geometricSeriesPartialSum_closedForm] using hdiv

/-- The real number `1 - 1/2^(N+1)` approaches the right endpoint of the open unit interval. -/
private noncomputable def geometricSeries_xNValue (N : ℕ) : ℝ :=
  1 - 1 / (2 : ℝ) ^ (N + 1)

/-- The number `1 - 1/2^(N+1)` is at least one half. -/
private lemma geometricSeries_xN_ge_half (N : ℕ) :
    (1 / 2 : ℝ) ≤ geometricSeries_xNValue N := by
  have htwo : (1 : ℝ) ≤ (2 : ℝ) := by norm_num
  have hpow_le :
      (1 : ℝ) / (2 : ℝ) ^ (N + 1) ≤ (1 : ℝ) / (2 : ℝ) ^ 1 := by
    exact one_div_pow_le_one_div_pow_of_le (a := (2 : ℝ)) htwo
      (Nat.succ_le_succ (Nat.zero_le N))
  have hpow_le' : (1 : ℝ) / (2 : ℝ) ^ (N + 1) ≤ (1 : ℝ) / (2 : ℝ) := by
    simpa using hpow_le
  dsimp [geometricSeries_xNValue]
  linarith

/-- The number `1 - 1/2^(N+1)` lies in the open unit interval. -/
private lemma geometricSeries_xN_mem (N : ℕ) :
    geometricSeries_xNValue N ∈ Set.Ioo (-1) 1 := by
  have hx_ge_half : (1 / 2 : ℝ) ≤ geometricSeries_xNValue N :=
    geometricSeries_xN_ge_half N
  have hx_pos : 0 < geometricSeries_xNValue N := by
    linarith
  have hbasepos : (0 : ℝ) < (2 : ℝ) := by
    norm_num
  have hpowpos : 0 < (2 : ℝ) ^ (N + 1) := by
    exact pow_pos hbasepos _
  have hpos : 0 < (1 : ℝ) / (2 : ℝ) ^ (N + 1) := by
    exact one_div_pos.mpr hpowpos
  have hx_lt_one : geometricSeries_xNValue N < 1 := by
    dsimp [geometricSeries_xNValue]
    linarith
  have hx_gt_negone : (-1 : ℝ) < geometricSeries_xNValue N := by
    linarith
  exact ⟨hx_gt_negone, hx_lt_one⟩

/-- For every geometric partial sum, some point of the open unit interval has error at least one half. -/
lemma geometricSeries_exists_large_error (N : ℕ) :
    ∃ x : {x : ℝ // x ∈ Set.Ioo (-1) 1},
      (1 / 2 : ℝ) ≤
        dist (seriesPartialSum geometricSeriesTermOnIoo N x) (geometricSeriesSumOnIoo x) := by
  let xNval : ℝ := geometricSeries_xNValue N
  have hxN_mem : xNval ∈ Set.Ioo (-1) 1 := by
    simpa [xNval] using geometricSeries_xN_mem N
  let xN : {x : ℝ // x ∈ Set.Ioo (-1) 1} := ⟨xNval, hxN_mem⟩
  refine ⟨xN, ?_⟩
  have hdist :
      dist (seriesPartialSum geometricSeriesTermOnIoo N xN) (geometricSeriesSumOnIoo xN) =
        |xNval ^ (N + 1) / (1 - xNval)| := by
    simpa [xNval] using geometricSeries_dist_to_limit xN N
  have hx_ge_half : (1 / 2 : ℝ) ≤ xNval := by
    simpa [xNval] using geometricSeries_xN_ge_half N
  have hx_nonneg : 0 ≤ xNval := by
    linarith
  have hnum_nonneg : 0 ≤ xNval ^ (N + 1) := by
    exact pow_nonneg hx_nonneg _
  have hx_lt_one : xNval < 1 := hxN_mem.2
  have hden_pos : 0 < 1 - xNval := by
    linarith
  have hden_nonneg : 0 ≤ 1 - xNval := le_of_lt hden_pos
  have hratio_nonneg : 0 ≤ xNval ^ (N + 1) / (1 - xNval) := by
    exact div_nonneg hnum_nonneg hden_nonneg
  have habs :
      |xNval ^ (N + 1) / (1 - xNval)| = xNval ^ (N + 1) / (1 - xNval) := by
    exact abs_of_nonneg hratio_nonneg
  have hhalf_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) := by
    linarith
  have hpow_le :
      (1 / 2 : ℝ) ^ (N + 1) ≤ xNval ^ (N + 1) := by
    exact pow_le_pow_left₀ hhalf_nonneg hx_ge_half (N + 1)
  have hpow_le' : (1 : ℝ) / (2 : ℝ) ^ (N + 1) ≤ xNval ^ (N + 1) := by
    simpa [one_div_pow] using hpow_le
  have hden_eq : 1 - xNval = (1 : ℝ) / (2 : ℝ) ^ (N + 1) := by
    dsimp [xNval, geometricSeries_xNValue]
    ring
  have hineq : 1 - xNval ≤ xNval ^ (N + 1) := by
    simpa [hden_eq] using hpow_le'
  have hratio : (1 : ℝ) ≤ xNval ^ (N + 1) / (1 - xNval) := by
    exact (one_le_div hden_pos).2 hineq
  have hdist_ge_one : (1 : ℝ) ≤
      dist (seriesPartialSum geometricSeriesTermOnIoo N xN) (geometricSeriesSumOnIoo xN) := by
    have habs_le : (1 : ℝ) ≤ |xNval ^ (N + 1) / (1 - xNval)| := by
      simpa [habs] using hratio
    simpa [hdist] using habs_le
  linarith

/-- The one-based geometric series converges pointwise, but not uniformly, on the open unit interval. -/
theorem geometricSeries_pointwise_not_uniform :
    seriesConverges geometricSeriesTermOnIoo geometricSeriesSumOnIoo
        SeriesConvergenceMode.pointwise ∧
      ¬ seriesConverges geometricSeriesTermOnIoo geometricSeriesSumOnIoo
        SeriesConvergenceMode.uniform := by
  refine ⟨geometricSeries_pointwise, ?_⟩
  intro huniform
  have hhalfpos : (0 : ℝ) < (1 / 2 : ℝ) := by
    norm_num
  have hε := (Metric.tendstoUniformly_iff).1 huniform (1 / 2 : ℝ) hhalfpos
  rcases Filter.eventually_atTop.1 hε with ⟨N, hN⟩
  rcases geometricSeries_exists_large_error N with ⟨x, hx⟩
  have hN' : dist (geometricSeriesSumOnIoo x)
      (seriesPartialSum geometricSeriesTermOnIoo N x) < (1 / 2 : ℝ) :=
    hN N (le_rfl) x
  have hN'' :
      dist (seriesPartialSum geometricSeriesTermOnIoo N x) (geometricSeriesSumOnIoo x)
        < (1 / 2 : ℝ) := by
    simpa [dist_comm] using hN'
  exact (not_lt_of_ge hx) hN''

/-- The geometric series term function on `[-r,r]` given by `x ↦ x^n`. -/
def geometricSeriesTermOnIcc (r : ℝ) (n : ℕ) (x : {x : ℝ // x ∈ Set.Icc (-r) r}) : ℝ :=
  (x : ℝ) ^ n

/-- The geometric series sum function on `[-r,r]` given by `x ↦ x/(1-x)`. -/
noncomputable def geometricSeriesSumOnIcc (r : ℝ)
    (x : {x : ℝ // x ∈ Set.Icc (-r) r}) : ℝ :=
  (x : ℝ) / (1 - (x : ℝ))

/-- The absolute value of the `n`th power on `[-r,r]` is at most `r^n`. -/
lemma geometricSeriesTermOnIcc_abs_le {r : ℝ} (n : ℕ)
    (x : {x : ℝ // x ∈ Set.Icc (-r) r}) :
    |((x : ℝ) ^ n)| ≤ r ^ n := by
  have hle : |(x : ℝ)| ≤ r := abs_le.mpr x.property
  have hpow : |(x : ℝ)| ^ n ≤ r ^ n :=
    pow_le_pow_left₀ (abs_nonneg _) hle _
  have hpow' : |(x : ℝ) ^ n| = |(x : ℝ)| ^ n := by
    simp [abs_pow]
  rw [hpow']
  exact hpow

/-- For positive `r`, the supremum norm of the `n`th power on `[-r,r]` is exactly `r^n`. -/
lemma geometricSeriesTermOnIcc_supNorm {r : ℝ} (hr0 : 0 < r)
    (n : ℕ) (h : IsBoundedRealFunction (geometricSeriesTermOnIcc r n)) :
    supNorm ⟨geometricSeriesTermOnIcc r n, h⟩ = r ^ n := by
  have hbdd :
      BddAbove
        (Set.range fun x : {x : ℝ // x ∈ Set.Icc (-r) r} =>
          |geometricSeriesTermOnIcc r n x|) :=
    bddAbove_range_abs (f := ⟨geometricSeriesTermOnIcc r n, h⟩)
  have hrmem : r ∈ Set.Icc (-r) r := by
    have hr0' : 0 ≤ r := le_of_lt hr0
    have hleft : -r ≤ r := neg_le_self hr0'
    exact ⟨hleft, le_rfl⟩
  let x0 : {x : ℝ // x ∈ Set.Icc (-r) r} := ⟨r, hrmem⟩
  have hne :
      (Set.range fun x : {x : ℝ // x ∈ Set.Icc (-r) r} =>
        |geometricSeriesTermOnIcc r n x|).Nonempty := by
    refine ⟨|geometricSeriesTermOnIcc r n x0|, ?_⟩
    exact ⟨x0, rfl⟩
  have hupper :
      ∀ y ∈ Set.range fun x : {x : ℝ // x ∈ Set.Icc (-r) r} =>
        |geometricSeriesTermOnIcc r n x|, y ≤ r ^ n := by
    intro y hy
    rcases hy with ⟨x, rfl⟩
    exact geometricSeriesTermOnIcc_abs_le n x
  have hle :
      sSup (Set.range fun x : {x : ℝ // x ∈ Set.Icc (-r) r} =>
          |geometricSeriesTermOnIcc r n x|) ≤ r ^ n :=
    csSup_le hne hupper
  have hx0mem :
      |geometricSeriesTermOnIcc r n x0| ∈
        Set.range fun x : {x : ℝ // x ∈ Set.Icc (-r) r} =>
          |geometricSeriesTermOnIcc r n x| := by
    exact ⟨x0, rfl⟩
  have hnonneg : 0 ≤ r ^ n := by
    exact pow_nonneg (le_of_lt hr0) _
  have hx0val : |geometricSeriesTermOnIcc r n x0| = r ^ n := by
    simp [geometricSeriesTermOnIcc, x0, abs_of_nonneg hnonneg]
  have hge :
      r ^ n ≤
        sSup (Set.range fun x : {x : ℝ // x ∈ Set.Icc (-r) r} =>
          |geometricSeriesTermOnIcc r n x|) := by
    have hle' :
        |geometricSeriesTermOnIcc r n x0| ≤
          sSup (Set.range fun x : {x : ℝ // x ∈ Set.Icc (-r) r} =>
            |geometricSeriesTermOnIcc r n x|) :=
      le_csSup hbdd hx0mem
    simpa [hx0val] using hle'
  have hsup :
      sSup (Set.range fun x : {x : ℝ // x ∈ Set.Icc (-r) r} =>
          |geometricSeriesTermOnIcc r n x|) = r ^ n := by
    exact le_antisymm hle hge
  simpa [supNorm] using hsup

/-- When `|x| < 1`, the sum of the positive powers of `x` is `x/(1-x)`. -/
private lemma geometricSeries_tsum_pow_succ_eq_div {x : ℝ} (hx : |x| < 1) :
    (∑' n : ℕ, x ^ (n + 1)) = x / (1 - x) := by
  have hx' : ‖x‖ < 1 := by
    simpa [Real.norm_eq_abs] using hx
  calc
    (∑' n : ℕ, x ^ (n + 1)) = ∑' n : ℕ, x * x ^ n := by
      refine tsum_congr ?_
      intro n
      simp [pow_succ, mul_comm]
    _ = x * ∑' n : ℕ, x ^ n := by
      simpa using (tsum_mul_left (a := x) (f := fun n : ℕ => x ^ n))
    _ = x * (1 - x)⁻¹ := by
      simp [tsum_geometric_of_norm_lt_one hx']
    _ = x / (1 - x) := by
      simp [div_eq_mul_inv]

/-- For `0 < r < 1`, powers on `[-r,r]` are continuous and bounded with supremum norm `r^n`,
and their one-based series converges uniformly to the continuous function `x/(1-x)`. -/
theorem geometricSeries_uniform_on_Icc {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ n, Continuous (geometricSeriesTermOnIcc r n)) ∧
    (∀ n, IsBoundedRealFunction (geometricSeriesTermOnIcc r n)) ∧
    (∀ n, ∃ h : IsBoundedRealFunction (geometricSeriesTermOnIcc r n),
      supNorm ⟨geometricSeriesTermOnIcc r n, h⟩ = r ^ n) ∧
    seriesConverges (geometricSeriesTermOnIcc r) (geometricSeriesSumOnIcc r)
      SeriesConvergenceMode.uniform ∧
    Continuous (geometricSeriesSumOnIcc r) := by
  have hcont : ∀ n, Continuous (geometricSeriesTermOnIcc r n) := by
    intro n
    simpa [geometricSeriesTermOnIcc] using! (continuous_subtype_val.pow n)
  have hbounded : ∀ n, IsBoundedRealFunction (geometricSeriesTermOnIcc r n) := by
    intro n
    refine ⟨r ^ n, ?_, ?_⟩
    · exact pow_nonneg (le_of_lt hr0) _
    · intro x
      exact geometricSeriesTermOnIcc_abs_le n x
  have hsup :
      ∀ n, ∃ h : IsBoundedRealFunction (geometricSeriesTermOnIcc r n),
        supNorm ⟨geometricSeriesTermOnIcc r n, h⟩ = r ^ n := by
    intro n
    refine ⟨hbounded n, ?_⟩
    exact geometricSeriesTermOnIcc_supNorm hr0 n (hbounded n)
  have hsum :
      Summable (fun n => supNorm ⟨geometricSeriesTermOnIcc r n, hbounded n⟩) := by
    have hgeom : Summable (fun n : ℕ => r ^ n) :=
      summable_geometric_of_lt_one (le_of_lt hr0) hr1
    refine hgeom.congr ?_
    intro n
    exact (geometricSeriesTermOnIcc_supNorm hr0 n (hbounded n)).symm
  have hunif :
      TendstoUniformly (fun N => seriesPartialSum (geometricSeriesTermOnIcc r) N)
        (fun x => ∑' n, geometricSeriesTermOnIcc r (n + 1) x) Filter.atTop :=
    tendstoUniformly_seriesPartialSum_tsum
      (f := geometricSeriesTermOnIcc r) hbounded hsum
  have hsum_ident :
      (fun x => ∑' n, geometricSeriesTermOnIcc r (n + 1) x) =
        geometricSeriesSumOnIcc r := by
    funext x
    have hxabs : |(x : ℝ)| < 1 := by
      exact lt_of_le_of_lt (abs_le.mpr x.property) hr1
    simpa [geometricSeriesTermOnIcc, geometricSeriesSumOnIcc] using
      (geometricSeries_tsum_pow_succ_eq_div (x := (x : ℝ)) hxabs)
  have hunif' :
      TendstoUniformly (fun N => seriesPartialSum (geometricSeriesTermOnIcc r) N)
        (geometricSeriesSumOnIcc r) Filter.atTop := by
    simpa [hsum_ident] using hunif
  have hseries :
      seriesConverges (geometricSeriesTermOnIcc r) (geometricSeriesSumOnIcc r)
        SeriesConvergenceMode.uniform := by
    simpa [seriesConverges] using hunif'
  have hpartial :
      ∀ N, Continuous (seriesPartialSum (geometricSeriesTermOnIcc r) N) :=
    seriesPartialSum_continuous
      (f := geometricSeriesTermOnIcc r) hcont
  have hcontg : Continuous (geometricSeriesSumOnIcc r) := by
    have h_eventually :
        ∃ᶠ N in Filter.atTop,
          Continuous (seriesPartialSum (geometricSeriesTermOnIcc r) N) :=
      Filter.Frequently.of_forall hpartial
    exact TendstoUniformly.continuous hunif' h_eventually
  refine ⟨hcont, ?_⟩
  refine ⟨hbounded, ?_⟩
  refine ⟨hsup, ?_⟩
  exact ⟨hseries, hcontg⟩

/-- The scaled geometric rational expression equals the inverse of one minus its ratio. -/
private lemma scaledGeometric_closedForm
    (r x : ℝ) (hr : 0 < r) (hx : |x| < r) :
    r / (r - x) = (1 - x / r)⁻¹ := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hxRight : x < r := (abs_lt.mp hx).2
  have hsubPos : 0 < r - x := sub_pos.mpr hxRight
  have hsub : r - x ≠ 0 := ne_of_gt hsubPos
  have hRewrite : 1 - x / r = (r - x) / r := by
    calc
      1 - x / r = r / r - x / r := by rw [div_self hr0]
      _ = (r - x) / r := by rw [sub_div]
  calc
    r / (r - x) = ((r - x) / r)⁻¹ := by
      field_simp [hr0, hsub]
    _ = (1 - x / r)⁻¹ := by
      rw [hRewrite]

/-- Inside a positive radius, the scaled geometric series sums to the radius divided by its difference from the argument. -/
theorem scaledGeometricSeries_tsum
    (r x : ℝ) (hr : 0 < r) (hx : |x| < r) :
    r / (r - x) = ∑' n : ℕ, x ^ n * (r⁻¹) ^ n := by
  have hRatio : |x / r| < 1 := by
    rw [abs_div, abs_of_pos hr]
    exact (div_lt_one hr).2 hx
  have hClosed : r / (r - x) = (1 - x / r)⁻¹ :=
    scaledGeometric_closedForm r x hr hx
  have hPowRewrite :
      (fun n : ℕ => (x / r) ^ n) = (fun n : ℕ => x ^ n * (r⁻¹) ^ n) := by
    funext n
    rw [div_eq_mul_inv, mul_pow]
  have hTsumRewrite :
      (∑' n : ℕ, (x / r) ^ n) = ∑' n : ℕ, x ^ n * (r⁻¹) ^ n := by
    exact congrArg tsum hPowRewrite
  calc
    r / (r - x) = (1 - x / r)⁻¹ := hClosed
    _ = ∑' n : ℕ, (x / r) ^ n := by
      symm
      exact tsum_geometric_of_abs_lt_one hRatio
    _ = ∑' n : ℕ, x ^ n * (r⁻¹) ^ n := hTsumRewrite

/-- A factorial-ratio geometric term equals a scaled binomial-coefficient term. -/
private lemma scaledGeometric_factorialTerm
    (r x : ℝ) (m n : ℕ) :
    ((Nat.factorial (n + m) : ℝ) /
        ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
      x ^ n * (r⁻¹) ^ (n + m) =
      (r⁻¹) ^ m * ((Nat.choose (n + m) m : ℝ) * (x / r) ^ n) := by
  have hchoose :
      ((Nat.factorial (n + m) : ℝ) /
          ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) =
        (Nat.choose (n + m) m : ℝ) := by
    symm
    simpa [Nat.add_sub_cancel] using
      (Nat.cast_choose (K := ℝ) (a := m) (b := n + m) (Nat.le_add_left m n))
  have hpow : x ^ n * (r⁻¹) ^ n = (x / r) ^ n := by
    rw [div_eq_mul_inv, mul_pow]
  calc
    ((Nat.factorial (n + m) : ℝ) /
          ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
        x ^ n * (r⁻¹) ^ (n + m)
        = (Nat.choose (n + m) m : ℝ) * x ^ n * (r⁻¹) ^ (n + m) := by
          rw [hchoose]
    _ = (Nat.choose (n + m) m : ℝ) * x ^ n * ((r⁻¹) ^ n * (r⁻¹) ^ m) := by
          rw [pow_add]
    _ = (Nat.choose (n + m) m : ℝ) * (x ^ n * (r⁻¹) ^ n) * (r⁻¹) ^ m := by
          ac_rfl
    _ = (Nat.choose (n + m) m : ℝ) * (x / r) ^ n * (r⁻¹) ^ m := by
          rw [hpow]
    _ = (r⁻¹) ^ m * ((Nat.choose (n + m) m : ℝ) * (x / r) ^ n) := by
          ac_rfl

/-- A higher power of the scaled geometric denominator equals the scaled binomial generating function. -/
private lemma scaledGeometric_higherClosedForm
    (r x : ℝ) (m : ℕ) (hr : 0 < r) (hx : |x| < r) :
    r / (r - x) ^ (m + 1) = (r⁻¹) ^ m * (1 / (1 - x / r) ^ (m + 1)) := by
  have hr0 : r ≠ 0 := ne_of_gt hr
  have hbase : r / (r - x) = (1 - x / r)⁻¹ :=
    scaledGeometric_closedForm r x hr hx
  have hmul : (r⁻¹) ^ m * r ^ (m + 1) = r := by
    calc
      (r⁻¹) ^ m * r ^ (m + 1) = (r⁻¹) ^ m * (r ^ m * r) := by rw [pow_succ]
      _ = ((r⁻¹) ^ m * r ^ m) * r := by rw [mul_assoc]
      _ = ((r⁻¹ * r) ^ m) * r := by rw [← mul_pow]
      _ = (1 : ℝ) ^ m * r := by rw [inv_mul_cancel₀ hr0]
      _ = r := by simp
  have hEq :
      (r⁻¹) ^ m * (1 / (1 - x / r) ^ (m + 1)) = r / (r - x) ^ (m + 1) := by
    calc
      (r⁻¹) ^ m * (1 / (1 - x / r) ^ (m + 1))
          = (r⁻¹) ^ m * (((1 - x / r) ^ (m + 1))⁻¹) := by
            simp [one_div]
      _ = (r⁻¹) ^ m * (((1 - x / r)⁻¹) ^ (m + 1)) := by
            rw [← inv_pow]
      _ = (r⁻¹) ^ m * ((r / (r - x)) ^ (m + 1)) := by
            rw [hbase]
      _ = (r⁻¹) ^ m * (r ^ (m + 1) / (r - x) ^ (m + 1)) := by
            rw [div_pow]
      _ = ((r⁻¹) ^ m * r ^ (m + 1)) / (r - x) ^ (m + 1) := by
            rw [mul_div_assoc]
      _ = r / (r - x) ^ (m + 1) := by
            rw [hmul]
  exact hEq.symm

/-- The factorial-ratio geometric series sums to the scaled binomial generating function. -/
private lemma scaledGeometric_tsum_closedForm
    (r x : ℝ) (m : ℕ) (hr : 0 < r) (hx : |x| < r) :
    (∑' n : ℕ,
        ((Nat.factorial (n + m) : ℝ) /
            ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
          x ^ n * (r⁻¹) ^ (n + m)) =
      (r⁻¹) ^ m * (1 / (1 - x / r) ^ (m + 1)) := by
  have hRatio : |x / r| < 1 := by
    rw [abs_div, abs_of_pos hr]
    exact (div_lt_one hr).2 hx
  have htermRewrite :
      (fun n : ℕ =>
        ((Nat.factorial (n + m) : ℝ) /
            ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
          x ^ n * (r⁻¹) ^ (n + m)) =
        (fun n : ℕ => (r⁻¹) ^ m * ((Nat.choose (n + m) m : ℝ) * (x / r) ^ n)) := by
    funext n
    exact
      scaledGeometric_factorialTerm
        r x m n
  calc
    (∑' n : ℕ,
        ((Nat.factorial (n + m) : ℝ) /
            ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
          x ^ n * (r⁻¹) ^ (n + m))
        = ∑' n : ℕ, (r⁻¹) ^ m * ((Nat.choose (n + m) m : ℝ) * (x / r) ^ n) := by
          exact congrArg tsum htermRewrite
    _ = (r⁻¹) ^ m * (∑' n : ℕ, (Nat.choose (n + m) m : ℝ) * (x / r) ^ n) := by
          rw [tsum_mul_left]
    _ = (r⁻¹) ^ m * (1 / (1 - x / r) ^ (m + 1)) := by
          rw [tsum_choose_mul_geometric_of_norm_lt_one m hRatio]

/-- The factorial-ratio geometric series is absolutely summable inside its positive radius. -/
lemma summable_abs_scaledGeometricSeries
    (r x : ℝ) (m : ℕ) (hr : 0 < r) (hx : |x| < r) :
    Summable
      (fun n : ℕ =>
        |((Nat.factorial (n + m) : ℝ) /
            ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
          x ^ n * (r⁻¹) ^ (n + m)|) := by
  have hRatio : |x / r| < 1 := by
    rw [abs_div, abs_of_pos hr]
    exact (div_lt_one hr).2 hx
  have hSummableChoose :
      Summable (fun n : ℕ => (Nat.choose (n + m) m : ℝ) * (x / r) ^ n) :=
    summable_choose_mul_geometric_of_norm_lt_one m hRatio
  have hSummableScaled :
      Summable (fun n : ℕ => (r⁻¹) ^ m * ((Nat.choose (n + m) m : ℝ) * (x / r) ^ n)) :=
    hSummableChoose.mul_left ((r⁻¹) ^ m)
  have hAbsRewrite :
      (fun n : ℕ =>
        |((Nat.factorial (n + m) : ℝ) /
            ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
          x ^ n * (r⁻¹) ^ (n + m)|) =
        (fun n : ℕ => |(r⁻¹) ^ m * ((Nat.choose (n + m) m : ℝ) * (x / r) ^ n)|) := by
    funext n
    rw [scaledGeometric_factorialTerm r x m n]
  rw [hAbsRewrite]
  exact hSummableScaled.abs

/-- The factorial-ratio geometric series evaluates to the corresponding rational function and converges absolutely inside its positive radius. -/
theorem scaledGeometricSeries_tsum_and_summable_abs
    (r x : ℝ) (m : ℕ) (hr : 0 < r) (hx : |x| < r) :
    r / (r - x) ^ (m + 1) =
        ∑' n : ℕ,
          ((Nat.factorial (n + m) : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
            x ^ n * (r⁻¹) ^ (n + m) ∧
      Summable
        (fun n : ℕ =>
          |((Nat.factorial (n + m) : ℝ) /
              ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
            x ^ n * (r⁻¹) ^ (n + m)|) := by
  constructor
  · calc
      r / (r - x) ^ (m + 1) = (r⁻¹) ^ m * (1 / (1 - x / r) ^ (m + 1)) :=
        scaledGeometric_higherClosedForm r x m hr hx
      _ =
          ∑' n : ℕ,
            ((Nat.factorial (n + m) : ℝ) /
                ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ))) *
              x ^ n * (r⁻¹) ^ (n + m) := by
            symm
            exact
              scaledGeometric_tsum_closedForm
                r x m hr hx
  · exact summable_abs_scaledGeometricSeries r x m hr hx

open scoped Topology

/-- For `|x| < 1`, the series with terms `(-1)^n * (n + 1) * x^(n + 1)` is summable
with sum `x / (1 + 2*x + x^2)`; for `|x| > 1`, it is not summable. -/
lemma x_over_square_power_series :
    (∀ x : ℝ, |x| < 1 →
      Summable (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1)) ∧
        tsum (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1)) =
          x / (1 + 2 * x + x ^ 2)) ∧
    (∀ x : ℝ, 1 < |x| →
      ¬ Summable (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1))) := by
  constructor
  · intro x hx
    have hr : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
    -- the series with coefficients `(n + 1) (-x)^n` is summable
    have hsum_geom : Summable (fun n : ℕ => (-x) ^ n) :=
      summable_geometric_of_abs_lt_one (by simpa [abs_neg] using hx)
    have hsum_n_mul : Summable (fun n : ℕ => (n : ℝ) * (-x) ^ n) :=
      (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ)
            (r := -x) (by simpa [Real.norm_eq_abs, abs_neg] using hr)).summable
    have hsum_nplus :
        Summable (fun n : ℕ => ((n + 1 : ℝ) * (-x) ^ n)) := by
      have hfun :
          (fun n : ℕ => ((n + 1 : ℝ) * (-x) ^ n)) =
            fun n : ℕ => (n : ℝ) * (-x) ^ n + (-x) ^ n := by
        funext n; ring
      simpa [hfun] using hsum_n_mul.add hsum_geom
    have htsum_nplus :
        tsum (fun n : ℕ => ((n + 1 : ℝ) * (-x) ^ n)) = 1 / (1 + x) ^ 2 := by
      have htsum_add := hsum_n_mul.hasSum.add hsum_geom.hasSum
      have hfun :
          (fun n : ℕ => ((n + 1 : ℝ) * (-x) ^ n)) =
            fun n : ℕ => (n : ℝ) * (-x) ^ n + (-x) ^ n := by
        funext n; ring
      have htsum_add' :
          tsum (fun n : ℕ => (n : ℝ) * (-x) ^ n + (-x) ^ n) =
            tsum (fun n : ℕ => (n : ℝ) * (-x) ^ n) +
              tsum (fun n : ℕ => (-x) ^ n) := htsum_add.tsum_eq
      have htsum_n_mul :
          tsum (fun n : ℕ => (n : ℝ) * (-x) ^ n) = (-x) / (1 + x) ^ 2 := by
        have hden2 : (1 - (-x)) ^ 2 = (1 + x) ^ 2 := by ring
        simpa [hden2] using
          (tsum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ)
            (r := -x) (by simpa [Real.norm_eq_abs, abs_neg] using hr))
      have htsum_geom :
          tsum (fun n : ℕ => (-x) ^ n) = 1 / (1 + x) := by
        have hden : (1 - (-x)) = 1 + x := by ring
        simpa [hden] using
          (tsum_geometric_of_abs_lt_one (r := -x) (by simpa [abs_neg] using hx))
      calc
        tsum (fun n : ℕ => ((n + 1 : ℝ) * (-x) ^ n)) =
            tsum (fun n : ℕ => (n : ℝ) * (-x) ^ n + (-x) ^ n) := by
              simp [hfun]
        _ = tsum (fun n : ℕ => (n : ℝ) * (-x) ^ n) +
              tsum (fun n : ℕ => (-x) ^ n) := htsum_add'
        _ = (-x) / (1 + x) ^ 2 + 1 / (1 + x) := by
              simp [htsum_n_mul, htsum_geom]
        _ = 1 / (1 + x) ^ 2 := by
              have hx1 : (1 + x) ≠ 0 := by
                have hxlt : -1 < x := (abs_lt.mp hx).1
                linarith
              have hfrac : 1 / (1 + x) = (1 + x) / (1 + x) ^ 2 := by
                field_simp [hx1]
              calc
                (-x) / (1 + x) ^ 2 + 1 / (1 + x)
                    = (-x) / (1 + x) ^ 2 + (1 + x) / (1 + x) ^ 2 := by
                        simp [hfrac]
                _ = ((-x) + (1 + x)) / (1 + x) ^ 2 := by ring
                _ = 1 / (1 + x) ^ 2 := by ring
    have hsum_target :
        Summable (fun n : ℕ =>
          (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1)) := by
      -- rewrite the terms as `x * ((n+1) * (-x)^n)`
      have hfun :
          (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1)) =
            fun n : ℕ => x * ((n + 1 : ℝ) * (-x) ^ n) := by
        funext n
        calc
          (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1)
              = (-1 : ℝ) ^ n * (n + 1 : ℝ) * (x ^ n * x) := by simp [pow_succ]
          _ = x * ((n + 1 : ℝ) * ((-1 : ℝ) ^ n * x ^ n)) := by ring
          _ = x * ((n + 1 : ℝ) * (-x) ^ n) := by
                have h := (mul_pow (-1 : ℝ) x n)
                simpa [mul_comm, mul_left_comm, mul_assoc] using
                  congrArg (fun t => x * ((n + 1 : ℝ) * t)) h.symm
      have h := hsum_nplus.mul_left x
      simpa [hfun] using h
    have htsum_target :
        tsum (fun n : ℕ =>
          (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1)) =
          x / (1 + 2 * x + x ^ 2) := by
      have hfun :
          (fun n : ℕ => (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1)) =
            fun n : ℕ => x * ((n + 1 : ℝ) * (-x) ^ n) := by
        funext n
        calc
          (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1)
              = (-1 : ℝ) ^ n * (n + 1 : ℝ) * (x ^ n * x) := by simp [pow_succ]
          _ = x * ((n + 1 : ℝ) * ((-1 : ℝ) ^ n * x ^ n)) := by ring
          _ = x * ((n + 1 : ℝ) * (-x) ^ n) := by
                have h := (mul_pow (-1 : ℝ) x n)
                simpa [mul_comm, mul_left_comm, mul_assoc] using
                  congrArg (fun t => x * ((n + 1 : ℝ) * t)) h.symm
      have htsum_mul :
          tsum (fun n : ℕ => x * ((n + 1 : ℝ) * (-x) ^ n)) =
            x * tsum (fun n : ℕ => ((n + 1 : ℝ) * (-x) ^ n)) := by
        simpa using
          (tsum_mul_left (a := x) (f := fun n : ℕ => ((n + 1 : ℝ) * (-x) ^ n)))
      have hxpos : (1 + x) ^ 2 = 1 + 2 * x + x ^ 2 := by ring
      calc
        tsum (fun n : ℕ =>
            (-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1))
            = x * tsum (fun n : ℕ => ((n + 1 : ℝ) * (-x) ^ n)) := by
                simpa [hfun] using htsum_mul
        _ = x * (1 / (1 + x) ^ 2) := by simp [htsum_nplus]
        _ = x / (1 + 2 * x + x ^ 2) := by
              simp [hxpos, div_eq_mul_inv]
    exact ⟨hsum_target, htsum_target⟩
  · intro x hx hsum
    -- terms do not tend to zero when `|x| > 1`
    have hxge : (1 : ℝ) ≤ |x| := le_of_lt hx
    have hxnonneg : 0 ≤ |x| := abs_nonneg x
    have hpow_ge : ∀ m : ℕ, (1 : ℝ) ≤ |x| ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m hm =>
          have hnonneg : 0 ≤ |x| ^ m := pow_nonneg hxnonneg _
          have hmul : (1 : ℝ) ≤ |x| ^ m * |x| := by nlinarith
          simpa [pow_succ] using hmul
    have hpow_lb : ∀ n : ℕ, (1 : ℝ) ≤ |x| ^ (n + 1) := by
      intro n
      simpa using hpow_ge (n + 1)
    have hbig :
        ∀ᶠ (n : ℕ) in Filter.atTop,
          (1 : ℝ) ≤ ‖(-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1)‖ :=
      Filter.Eventually.of_forall (fun n => by
        have hnorm :
            ‖(-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1)‖ =
              (n + 1 : ℝ) * |x| ^ (n + 1) := by
          have hpos : 0 ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.zero_le (n + 1)
          simp [Real.norm_eq_abs, hpos]
        have hpos : (1 : ℝ) ≤ (n + 1 : ℝ) := by
          exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
        have : (1 : ℝ) ≤ (n + 1 : ℝ) * |x| ^ (n + 1) := by nlinarith [hpow_lb n, hpos]
        simpa [hnorm] using this)
    have hlim := hsum.tendsto_atTop_zero
    have hsmall :
        ∀ᶠ (n : ℕ) in Filter.atTop,
          ‖(-1 : ℝ) ^ n * (n + 1 : ℝ) * x ^ (n + 1)‖ < (1 : ℝ) := by
      have hmem : {y : ℝ | ‖y‖ < 1} ∈ 𝓝 (0 : ℝ) := by
        simpa [Metric.ball, Real.dist_eq, Real.norm_eq_abs] using
          (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
      exact hlim.eventually hmem
    have hcontr := hsmall.and hbig
    rcases hcontr.exists with ⟨n, hnlt, hnge⟩
    exact not_lt_of_ge hnge hnlt

end ReasLib

/-- convert `|x| < 1` into the norm inequality
`‖x‖ < 1` used by geometric-series lemmas. -/
private lemma ReasLib.RealGeometric.norm_lt_one_of_abs_lt_one
    {x : ℝ} (hx : |x| < 1) : ‖x‖ < 1 := by
  simpa [Real.norm_eq_abs] using hx

/-- rewrite the geometric-series sum in the form
`1 / (1 - x)`. -/
private lemma ReasLib.RealGeometric.tsum_eq_one_div
    {x : ℝ} (hx : ‖x‖ < 1) :
    (∑' n : ℕ, x ^ n) = 1 / (1 - x) := by
  have hHasSum : HasSum (fun n : ℕ => x ^ n) ((1 - x)⁻¹) :=
    hasSum_geometric_of_norm_lt_one hx
  have hTsum : (∑' n : ℕ, x ^ n) = (1 - x)⁻¹ := hHasSum.tsum_eq
  simpa [one_div] using hTsum

/-- for every real number x with |x| < 1, the geometric
series ∑' n : ℕ, x^n converges and equals 1 / (1 - x). -/
theorem ReasLib.geometricSeries_summable_tsum
    (x : ℝ) (hx : |x| < 1) :
    Summable (fun n : ℕ => x ^ n) ∧
      (∑' n : ℕ, x ^ n) = 1 / (1 - x) := by
  have hNorm : ‖x‖ < 1 := ReasLib.RealGeometric.norm_lt_one_of_abs_lt_one hx
  have hSummable : Summable (fun n : ℕ => x ^ n) :=
    (hasSum_geometric_of_norm_lt_one (ξ := x) hNorm).summable
  have hTsum : (∑' n : ℕ, x ^ n) = 1 / (1 - x) :=
    ReasLib.RealGeometric.tsum_eq_one_div (x := x) hNorm
  exact And.intro hSummable hTsum

/-- convert `|x - 1/2| < 1/2` into the norm bound
`‖2 * (x - 1/2)‖ < 1` used by geometric-series lemmas. -/
private lemma ReasLib.RealGeometric.norm_lt_one_scaledShift
    {x : ℝ} (hx : |x - (1 / 2 : ℝ)| < (1 / 2 : ℝ)) :
    ‖(2 : ℝ) * (x - (1 / 2 : ℝ))‖ < 1 := by
  have hmul : (2 : ℝ) * |x - (1 / 2 : ℝ)| < (2 : ℝ) * (1 / 2 : ℝ) := by
    have htwo : (0 : ℝ) < 2 := by
      norm_num
    exact mul_lt_mul_of_pos_left hx htwo
  have hAbs : |(2 : ℝ) * (x - (1 / 2 : ℝ))| < 1 := by
    calc
      |(2 : ℝ) * (x - (1 / 2 : ℝ))|
          = |(2 : ℝ)| * |x - (1 / 2 : ℝ)| := by
            rw [abs_mul]
      _ = (2 : ℝ) * |x - (1 / 2 : ℝ)| := by
            norm_num
      _ < (2 : ℝ) * (1 / 2 : ℝ) := hmul
      _ = 1 := by
            norm_num
  simpa [Real.norm_eq_abs] using hAbs

/-- rewrite the centered-series term as a scaled
geometric term in the ratio `2 * (x - 1/2)`. -/
private lemma ReasLib.RealGeometric.centeredTerm_eq_scaledGeometric
    (x : ℝ) (n : ℕ) :
    (2 : ℝ) ^ (n + 1) * (x - (1 / 2 : ℝ)) ^ n =
      2 * ((2 : ℝ) * (x - (1 / 2 : ℝ))) ^ n := by
  calc
    (2 : ℝ) ^ (n + 1) * (x - (1 / 2 : ℝ)) ^ n
        = ((2 : ℝ) ^ n * 2) * (x - (1 / 2 : ℝ)) ^ n := by
            rw [pow_succ]
    _ = 2 * ((2 : ℝ) ^ n * (x - (1 / 2 : ℝ)) ^ n) := by
          ring
    _ = 2 * ((2 : ℝ) * (x - (1 / 2 : ℝ))) ^ n := by
          rw [← mul_pow]

/-- the centered geometric series has the
closed-form sum `2 * (1 - 2*(x - 1/2))⁻¹`. -/
private lemma ReasLib.RealGeometric.hasSum_centeredSeries
    {x : ℝ} (hx : |x - (1 / 2 : ℝ)| < (1 / 2 : ℝ)) :
    HasSum
      (fun n : ℕ => (2 : ℝ) ^ (n + 1) * (x - (1 / 2 : ℝ)) ^ n)
      (2 * (1 - (2 : ℝ) * (x - (1 / 2 : ℝ)))⁻¹) := by
  have hNorm : ‖(2 : ℝ) * (x - (1 / 2 : ℝ))‖ < 1 :=
    ReasLib.RealGeometric.norm_lt_one_scaledShift hx
  have hGeom :
      HasSum
        (fun n : ℕ => ((2 : ℝ) * (x - (1 / 2 : ℝ))) ^ n)
        ((1 - (2 : ℝ) * (x - (1 / 2 : ℝ)))⁻¹) :=
    hasSum_geometric_of_norm_lt_one hNorm
  have hScaled :
      HasSum
        (fun n : ℕ => 2 * (((2 : ℝ) * (x - (1 / 2 : ℝ))) ^ n))
        (2 * ((1 - (2 : ℝ) * (x - (1 / 2 : ℝ)))⁻¹)) :=
    hGeom.mul_left (2 : ℝ)
  have hTermEq :
      (fun n : ℕ => (2 : ℝ) ^ (n + 1) * (x - (1 / 2 : ℝ)) ^ n) =
        (fun n : ℕ => 2 * (((2 : ℝ) * (x - (1 / 2 : ℝ))) ^ n)) := by
    funext n
    exact ReasLib.RealGeometric.centeredTerm_eq_scaledGeometric x n
  convert hScaled using 1

/-- simplify the centered closed form to
`1 / (1 - x)`. -/
private lemma ReasLib.RealGeometric.centeredSumValue
    (x : ℝ) :
    2 * (1 - (2 : ℝ) * (x - (1 / 2 : ℝ)))⁻¹ = 1 / (1 - x) := by
  by_cases h : 1 - x = 0
  · have hx : x = 1 := by
      linarith
    subst hx
    norm_num
  · have hrewrite : 1 - (2 : ℝ) * (x - (1 / 2 : ℝ)) = 2 * (1 - x) := by
      ring
    rw [hrewrite, one_div]
    have htwo : (2 : ℝ) ≠ 0 := by
      norm_num
    have hmul : 2 * (1 - x) ≠ 0 := mul_ne_zero htwo h
    field_simp [h, hmul]

/-- if `x : ℝ` satisfies `|x - 1/2| < 1/2`, then the geometric
series `∑' n : ℕ, 2^(n+1) * (x - 1/2)^n` converges and equals `1 / (1 - x)`. -/
theorem ReasLib.centeredGeometricSeries_summable_tsum
    (x : ℝ) (hx : |x - (1 / 2 : ℝ)| < (1 / 2 : ℝ)) :
    Summable (fun n : ℕ => (2 : ℝ) ^ (n + 1) * (x - (1 / 2 : ℝ)) ^ n) ∧
      (∑' n : ℕ, (2 : ℝ) ^ (n + 1) * (x - (1 / 2 : ℝ)) ^ n) = 1 / (1 - x) := by
  have hHasSum :
      HasSum
        (fun n : ℕ => (2 : ℝ) ^ (n + 1) * (x - (1 / 2 : ℝ)) ^ n)
        (2 * (1 - (2 : ℝ) * (x - (1 / 2 : ℝ)))⁻¹) :=
    ReasLib.RealGeometric.hasSum_centeredSeries hx
  have hSummable :
      Summable (fun n : ℕ => (2 : ℝ) ^ (n + 1) * (x - (1 / 2 : ℝ)) ^ n) :=
    hHasSum.summable
  have hTsumAux :
      (∑' n : ℕ, (2 : ℝ) ^ (n + 1) * (x - (1 / 2 : ℝ)) ^ n) =
        2 * (1 - (2 : ℝ) * (x - (1 / 2 : ℝ)))⁻¹ :=
    hHasSum.tsum_eq
  have hValueRewrite :
      2 * (1 - (2 : ℝ) * (x - (1 / 2 : ℝ)))⁻¹ = 1 / (1 - x) :=
    ReasLib.RealGeometric.centeredSumValue x
  constructor
  · exact hSummable
  · calc
      (∑' n : ℕ, (2 : ℝ) ^ (n + 1) * (x - (1 / 2 : ℝ)) ^ n)
          = 2 * (1 - (2 : ℝ) * (x - (1 / 2 : ℝ)))⁻¹ := hTsumAux
      _ = 1 / (1 - x) := hValueRewrite

section

open Filter
open scoped Topology BigOperators

noncomputable section

namespace Real

/-- For real `x` in `(-1, 1)`, the successor-indexed sum of `(n+1) * x^(n+1)` equals `x / (1 - x)^2`. -/
lemma tsum_succ_mul_pow_succ {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (∑' n : ℕ, (Nat.succ n : ℝ) * x ^ (Nat.succ n)) = x / (1 - x) ^ 2 := by
  have hx' : -1 < x ∧ x < 1 := by simpa using hx
  have hxabs : |x| < 1 := abs_lt.mpr hx'
  have hr : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hxabs
  have hsum_geom : Summable (fun n : ℕ => x ^ n) :=
    summable_geometric_of_abs_lt_one (by simpa using hxabs)
  have hsum_n_mul : Summable (fun n : ℕ => (n : ℝ) * x ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ)
          (r := x) hr).summable
  have htsum_nplus :
      tsum (fun n : ℕ => ((n + 1 : ℝ) * x ^ n)) = 1 / (1 - x) ^ 2 := by
    have htsum_add := hsum_n_mul.hasSum.add hsum_geom.hasSum
    have hfun :
        (fun n : ℕ => ((n + 1 : ℝ) * x ^ n)) =
          fun n : ℕ => (n : ℝ) * x ^ n + x ^ n := by
      funext n; ring
    have htsum_add' :
        tsum (fun n : ℕ => (n : ℝ) * x ^ n + x ^ n) =
          tsum (fun n : ℕ => (n : ℝ) * x ^ n) +
            tsum (fun n : ℕ => x ^ n) := htsum_add.tsum_eq
    have htsum_n_mul :
        tsum (fun n : ℕ => (n : ℝ) * x ^ n) = x / (1 - x) ^ 2 := by
      simpa using
        (tsum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ)
          (r := x) hr)
    have htsum_geom :
        tsum (fun n : ℕ => x ^ n) = 1 / (1 - x) := by
      simpa using
        (tsum_geometric_of_abs_lt_one (r := x) (by simpa using hxabs))
    have hx1 : (1 - x) ≠ 0 := by
      have hxlt : x < 1 := hx'.2
      linarith
    have hfrac : (1 : ℝ) / (1 - x) = (1 - x) / (1 - x) ^ 2 := by
      field_simp [hx1]
    calc
      tsum (fun n : ℕ => ((n + 1 : ℝ) * x ^ n))
          = tsum (fun n : ℕ => (n : ℝ) * x ^ n + x ^ n) := by
              simp [hfun]
      _ = tsum (fun n : ℕ => (n : ℝ) * x ^ n) +
            tsum (fun n : ℕ => x ^ n) := htsum_add'
      _ = x / (1 - x) ^ 2 + 1 / (1 - x) := by
            simp [htsum_n_mul, htsum_geom]
      _ = 1 / (1 - x) ^ 2 := by
            calc
              x / (1 - x) ^ 2 + 1 / (1 - x)
                  = x / (1 - x) ^ 2 + (1 - x) / (1 - x) ^ 2 := by
                      simp [hfrac]
              _ = (x + (1 - x)) / (1 - x) ^ 2 := by ring
              _ = 1 / (1 - x) ^ 2 := by ring
  have hfun :
      (fun n : ℕ => (Nat.succ n : ℝ) * x ^ (Nat.succ n)) =
        fun n : ℕ => x * ((n + 1 : ℝ) * x ^ n) := by
    funext n
    calc
      (Nat.succ n : ℝ) * x ^ (Nat.succ n)
          = (n + 1 : ℝ) * (x ^ n * x) := by
              simp [Nat.succ_eq_add_one, pow_succ]
      _ = x * ((n + 1 : ℝ) * x ^ n) := by ring
  have htsum_mul :
      tsum (fun n : ℕ => x * ((n + 1 : ℝ) * x ^ n)) =
        x * tsum (fun n : ℕ => ((n + 1 : ℝ) * x ^ n)) := by
    simpa using
      (tsum_mul_left (a := x) (f := fun n : ℕ => ((n + 1 : ℝ) * x ^ n)))
  calc
    (∑' n : ℕ, (Nat.succ n : ℝ) * x ^ (Nat.succ n))
        = tsum (fun n : ℕ => x * ((n + 1 : ℝ) * x ^ n)) := by
            refine tsum_congr ?_
            intro n
            exact congrArg (fun f => f n) hfun
    _ = x * tsum (fun n : ℕ => ((n + 1 : ℝ) * x ^ n)) := htsum_mul
    _ = x * (1 / (1 - x) ^ 2) := by simp [htsum_nplus]
    _ = x / (1 - x) ^ 2 := by simp [div_eq_mul_inv]

end Real

end

end
