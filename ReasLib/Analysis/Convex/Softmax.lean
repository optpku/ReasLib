/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: the contributors to this file
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import ReasLib.Analysis.Convex.StandardSimplex

/-!
# Softmax and entropy on the standard simplex

`softmax_point` normalizes the coordinate exponentials. In positive dimension
it has strictly positive coordinates summing to one, and it is invariant under
adding a common constant to the scores.

The softmax point uniquely minimizes the sum of negative entropy and a linear
term on the standard simplex. The objective gap is a weighted sum of
logarithmic ratios. Equivalently, the maximum of the linear payoff plus entropy
is the log-sum-exp of the scores, attained at the softmax point.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 3.
* R. Tyrrell Rockafellar, *Convex Analysis*, Section 16.
-/

@[expose] public section

open scoped BigOperators Matrix

noncomputable section

variable {n : ℕ}

/-- The normalized exponential coordinates of `y`, obtained by dividing each exponential
by the sum of all exponentials. -/
def softmax_point (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ Real.exp (y i) / ∑ j, Real.exp (y j)

/-- The entropy-linear objective
`x ↦ ∑ i, x i * log (x i) - ∑ i, y i * x i` on `ℝ^n`, modeled as `Fin n → ℝ`. -/
def entropy_linear_objective (y x : Fin n → ℝ) : ℝ :=
  ∑ i, x i * Real.log (x i) - ∑ i, y i * x i

/-- Every coordinate of the softmax point is strictly positive. -/
theorem softmax_point_pos (y : Fin n → ℝ) (i : Fin n) :
    0 < softmax_point y i := by
  have hdenom_pos : 0 < ∑ j, Real.exp (y j) := by
    refine lt_of_lt_of_le (Real.exp_pos (y i)) ?_
    exact Finset.single_le_sum (fun j _ ↦ le_of_lt (Real.exp_pos (y j))) (by simp)
  exact div_pos (Real.exp_pos (y i)) hdenom_pos

/-- The coordinates of the softmax point sum to `1` whenever `Fin n` is nonempty. -/
@[simp] theorem sum_softmax_point [NeZero n] (y : Fin n → ℝ) :
    ∑ i, softmax_point y i = 1 := by
  let i : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hsum_pos : 0 < ∑ j, Real.exp (y j) := by
    refine lt_of_lt_of_le (Real.exp_pos (y i)) ?_
    exact Finset.single_le_sum (fun j _ ↦ le_of_lt (Real.exp_pos (y j))) (by simp)
  calc
    ∑ j, softmax_point y j = (∑ j, Real.exp (y j)) * (∑ j, Real.exp (y j))⁻¹ := by
      simp [softmax_point, div_eq_mul_inv, Finset.sum_mul]
    _ = 1 := by
      rw [mul_inv_cancel₀ hsum_pos.ne']

/-- Every softmax coordinate is at most `1` in nonzero dimension. -/
theorem softmax_point_le_one [NeZero n] (y : Fin n → ℝ) (i : Fin n) :
    softmax_point y i ≤ 1 := by
  -- Compare a single nonnegative softmax coordinate with the full simplex sum.
  have hle_sum : softmax_point y i ≤ ∑ j, softmax_point y j := by
    simpa using
      (Finset.single_le_sum
        (fun j _ ↦ le_of_lt (softmax_point_pos y j))
        (by simp : i ∈ (Finset.univ : Finset (Fin n))))
  simpa using hle_sum.trans_eq (sum_softmax_point y)

/-- For `n ≠ 0`, the softmax point is a point of the standard simplex `stdSimplex ℝ (Fin n)`. -/
theorem softmax_point_mem_stdSimplex [NeZero n] (y : Fin n → ℝ) :
    softmax_point y ∈ standardSimplex ℝ (Fin n) := by
  refine ⟨fun i ↦ le_of_lt (softmax_point_pos y i), sum_softmax_point y⟩

/-- Adding the same constant to every softmax weight does not change the normalized point. -/
theorem softmax_point_add_const (y : Fin n → ℝ) (c : ℝ) :
    softmax_point (fun i ↦ y i + c) = softmax_point y := by
  funext i
  calc
    softmax_point (fun j ↦ y j + c) i
        = (Real.exp (y i) * Real.exp c) / ((∑ j, Real.exp (y j)) * Real.exp c) := by
            simp [softmax_point, Real.exp_add, Finset.sum_mul]
    _ = softmax_point y i := by
      rw [mul_div_mul_right _ _ (Real.exp_ne_zero c), softmax_point]

/-- A point of the standard simplex over `Fin n` forces `n ≠ 0`. -/
lemma neZero_of_mem_stdSimplex {x : Fin n → ℝ} (hx : x ∈ standardSimplex ℝ (Fin n)) : NeZero n := by
  refine ⟨?_⟩
  intro hn
  subst n
  have hsum := hx.2
  simp at hsum

/-- Each softmax coordinate has logarithm
`y i - log (∑ j, exp (y j))`. -/
lemma softmax_point_log (y : Fin n → ℝ) (i : Fin n) :
    Real.log (softmax_point y i) = y i - Real.log (∑ j, Real.exp (y j)) := by
  -- Expand the normalized coordinate and simplify the logarithms of `exp` and the denominator.
  have hsum_pos : 0 < ∑ j, Real.exp (y j) := by
    refine lt_of_lt_of_le (Real.exp_pos (y i)) ?_
    exact Finset.single_le_sum (fun j _ ↦ le_of_lt (Real.exp_pos (y j))) (by simp)
  rw [show softmax_point y i = Real.exp (y i) / ∑ j, Real.exp (y j) by rfl]
  rw [Real.log_div (Real.exp_ne_zero _) hsum_pos.ne', Real.log_exp]

/-- Evaluating `entropy_linear_objective y` at the softmax point
produces the normalized log-partition value `-log (∑ j, exp (y j))`. -/
lemma entropyLinearObjective_softmax_eq_negLogSumExp [NeZero n] (y : Fin n → ℝ) :
    entropy_linear_objective y (softmax_point y) = -Real.log (∑ j, Real.exp (y j)) := by
  -- Rewrite each softmax logarithm by the normalization identity and use that softmax sums to `1`.
  calc
    entropy_linear_objective y (softmax_point y)
        = ∑ i, softmax_point y i * Real.log (softmax_point y i) -
            ∑ i, softmax_point y i * y i := by
            simp [entropy_linear_objective, mul_comm]
    _ = ∑ i, (softmax_point y i * Real.log (softmax_point y i) - softmax_point y i * y i) := by
          rw [Finset.sum_sub_distrib]
    _ = ∑ i, softmax_point y i * (Real.log (softmax_point y i) - y i) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          ring
    _ = ∑ i, softmax_point y i * (-Real.log (∑ j, Real.exp (y j))) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [softmax_point_log (y := y) i]
          ring
    _ = (∑ i, softmax_point y i) * (-Real.log (∑ j, Real.exp (y j))) := by
          rw [Finset.sum_mul]
    _ = -Real.log (∑ j, Real.exp (y j)) := by
          simp

/-- The softmax objective gap is the weighted logarithmic ratio
`∑ i, x i * log (softmax_point y i / x i)`. -/
lemma entropyLinearObjective_softmaxGap_eq_sumLogRatio
    (y x : Fin n → ℝ) (hx : x ∈ standardSimplex ℝ (Fin n)) :
    entropy_linear_objective y (softmax_point y) - entropy_linear_objective y x =
      ∑ i, x i * Real.log (softmax_point y i / x i) := by
  set Z : ℝ := ∑ j, Real.exp (y j) with hZ
  -- Convert the softmax value to the log-partition form, then collect the simplex weights.
  calc
    entropy_linear_objective y (softmax_point y) - entropy_linear_objective y x
        = -Real.log Z - (∑ i, x i * Real.log (x i) - ∑ i, y i * x i) := by
            rw [@entropyLinearObjective_softmax_eq_negLogSumExp n (neZero_of_mem_stdSimplex hx) y,
              entropy_linear_objective,
              hZ]
    _ = (∑ i, x i) * (-Real.log Z) - (∑ i, x i * Real.log (x i) - ∑ i, y i * x i) := by
          rw [hx.2]
          ring
    _ = ∑ i, x i * (-Real.log Z) - (∑ i, x i * Real.log (x i) - ∑ i, y i * x i) := by
          rw [Finset.sum_mul]
    _ = ∑ i, x i * (-Real.log Z) - ∑ i, x i * Real.log (x i) + ∑ i, y i * x i := by
          ring
    _ = ∑ i, (x i * (-Real.log Z) - x i * Real.log (x i)) + ∑ i, y i * x i := by
          rw [← Finset.sum_sub_distrib]
    _ = ∑ i, (x i * (-Real.log Z) - x i * Real.log (x i) + y i * x i) := by
          rw [← Finset.sum_add_distrib]
    _ = ∑ i, x i * (-Real.log Z - Real.log (x i) + y i) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          ring
    _ = ∑ i, x i * Real.log (softmax_point y i / x i) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          by_cases hxi : x i = 0
          · simp [hxi]
          · rw [Real.log_div (softmax_point_pos y i).ne' hxi, softmax_point_log (y := y) i, hZ]
            ring

/-- The weighted logarithmic softmax ratio is the logarithm of the
weighted geometric mean `∏ i, (softmax_point y i / x i) ^ (x i)`. -/
lemma softmaxRatio_logProd_eq_sumLogRatio
    (y x : Fin n → ℝ) (hx : x ∈ standardSimplex ℝ (Fin n)) :
    Real.log (∏ i, (softmax_point y i / x i) ^ x i) =
      ∑ i, x i * Real.log (softmax_point y i / x i) := by
  -- Every positive-weight ratio is positive, while zero-weight coordinates contribute `log 1 = 0`.
  rw [Real.log_prod]
  · refine Finset.sum_congr rfl ?_
    intro i _
    by_cases hxi : x i = 0
    · simp [hxi]
    · have hxi_pos : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm hxi)
      have hratio_pos : 0 < softmax_point y i / x i := div_pos (softmax_point_pos y i) hxi_pos
      rw [Real.log_rpow hratio_pos]
  · intro i _
    by_cases hxi : x i = 0
    · simp [hxi]
    · have hxi_pos : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm hxi)
      exact (Real.rpow_pos_of_pos (div_pos (softmax_point_pos y i) hxi_pos) _).ne'

/-- The arithmetic mean of the softmax ratios never exceeds `1`
on the simplex. -/
lemma softmaxRatio_arithMean_le_one
    (y x : Fin n → ℝ) (hx : x ∈ standardSimplex ℝ (Fin n)) :
    ∑ i, x i * (softmax_point y i / x i) ≤ 1 := by
  have hterm_eq : ∀ i : Fin n, x i ≠ 0 → x i * (softmax_point y i / x i) = softmax_point y i := by
    intro i hxi
    -- A nonzero simplex weight cancels from the corresponding softmax ratio term.
    calc
      x i * (softmax_point y i / x i)
          = (x i * (x i)⁻¹) * softmax_point y i := by
              rw [div_eq_mul_inv]
              ac_rfl
      _ = softmax_point y i := by
            rw [mul_inv_cancel₀ hxi, one_mul]
  -- Compare the weighted arithmetic mean termwise with the full softmax sum.
  calc
    ∑ i, x i * (softmax_point y i / x i) ≤ ∑ i, softmax_point y i := by
      refine Finset.sum_le_sum ?_
      intro i _
      by_cases hxi : x i = 0
      · simp [hxi, le_of_lt (softmax_point_pos y i)]
      · simpa [hterm_eq i hxi]
    _ = 1 := @sum_softmax_point n (neZero_of_mem_stdSimplex hx) y

-- Proof sketch: identify the softmax objective gap with a weighted logarithmic ratio, bound its
-- weighted geometric mean by its weighted arithmetic mean via AM-GM, and then use the simplex
-- normalization to show that the arithmetic mean is at most `1`.
/-- The softmax point minimizes `entropy_linear_objective y` on the
standard simplex. -/
lemma entropyLinearObjective_softmax_le
    (y x : Fin n → ℝ) (hx : x ∈ standardSimplex ℝ (Fin n)) :
    entropy_linear_objective y (softmax_point y) ≤ entropy_linear_objective y x := by
  let z : Fin n → ℝ := fun i ↦ softmax_point y i / x i
  have hz_nonneg : ∀ i ∈ Finset.univ, 0 ≤ z i := by
    intro i _
    by_cases hxi : x i = 0
    · simp [z, hxi]
    · exact div_nonneg (le_of_lt (softmax_point_pos y i)) (hx.1 i)
  have hgeom_le :
      ∏ i, z i ^ x i ≤ ∑ i, x i * z i := by
    exact Real.geom_mean_le_arith_mean_weighted (s := Finset.univ) x z
      (fun i _ ↦ hx.1 i) hx.2 hz_nonneg
  have hprod_pos : 0 < ∏ i, z i ^ x i := by
    refine Finset.prod_pos ?_
    intro i _
    by_cases hxi : x i = 0
    · simp [z, hxi]
    · have hxi_pos : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm hxi)
      exact Real.rpow_pos_of_pos (div_pos (softmax_point_pos y i) hxi_pos) _
  have hprod_le_one : ∏ i, z i ^ x i ≤ 1 := by
    calc
      ∏ i, z i ^ x i ≤ ∑ i, x i * z i := hgeom_le
      _ ≤ 1 := by
            simpa [z] using softmaxRatio_arithMean_le_one (y := y) (x := x) hx
  have hgap_nonpos :
      entropy_linear_objective y (softmax_point y) - entropy_linear_objective y x ≤ 0 := by
    -- Convert the KL-type gap to a logarithm of the weighted geometric mean and bound it by `0`.
    rw [entropyLinearObjective_softmaxGap_eq_sumLogRatio (y := y) (x := x) hx,
      ← softmaxRatio_logProd_eq_sumLogRatio (y := y) (x := x) hx]
    simpa using Real.log_le_log hprod_pos hprod_le_one
  exact sub_nonpos.mp hgap_nonpos

-- Proof sketch: equality in the softmax minimizer inequality forces equality in both the weighted
-- AM-GM step and the arithmetic-mean upper bound, so every simplex coordinate must be positive and
-- every softmax ratio must equal `1`.
/-- A simplex point with the same objective value as the softmax
point must equal that softmax point. -/
lemma softmax_eq_of_objective_eq
    (y x : Fin n → ℝ) (hx : x ∈ standardSimplex ℝ (Fin n))
    (heq : entropy_linear_objective y x = entropy_linear_objective y (softmax_point y)) :
    x = softmax_point y := by
  let z : Fin n → ℝ := fun i ↦ softmax_point y i / x i
  have hz_nonneg : ∀ i ∈ Finset.univ, 0 ≤ z i := by
    intro i _
    by_cases hxi : x i = 0
    · simp [z, hxi]
    · exact div_nonneg (le_of_lt (softmax_point_pos y i)) (hx.1 i)
  have hterm_eq : ∀ i : Fin n, x i ≠ 0 → x i * z i = softmax_point y i := by
    intro i hxi
    -- A nonzero simplex coordinate cancels from the corresponding softmax ratio.
    calc
      x i * z i = (x i * (x i)⁻¹) * softmax_point y i := by
        dsimp [z]
        rw [div_eq_mul_inv]
        ac_rfl
      _ = softmax_point y i := by
        rw [mul_inv_cancel₀ hxi, one_mul]
  have hgeom_le :
      ∏ i, z i ^ x i ≤ ∑ i, x i * z i := by
    exact Real.geom_mean_le_arith_mean_weighted (s := Finset.univ) x z
      (fun i _ ↦ hx.1 i) hx.2 hz_nonneg
  have hprod_pos : 0 < ∏ i, z i ^ x i := by
    refine Finset.prod_pos ?_
    intro i _
    by_cases hxi : x i = 0
    · simp [z, hxi]
    · have hxi_pos : 0 < x i := lt_of_le_of_ne (hx.1 i) (Ne.symm hxi)
      exact Real.rpow_pos_of_pos (div_pos (softmax_point_pos y i) hxi_pos) _
  have hgap_zero : ∑ i, x i * Real.log (softmax_point y i / x i) = 0 := by
    -- The objective values coincide, so the softmax gap vanishes exactly.
    rw [← entropyLinearObjective_softmaxGap_eq_sumLogRatio (y := y) (x := x) hx, heq, sub_self]
  have hprod_eq_one : ∏ i, z i ^ x i = 1 := by
    apply Real.eq_one_of_pos_of_log_eq_zero hprod_pos
    rw [softmaxRatio_logProd_eq_sumLogRatio (y := y) (x := x) hx]
    simpa [z] using hgap_zero
  have harith_eq_one : ∑ i, x i * z i = 1 := by
    refine le_antisymm ?_ ?_
    · simpa [z] using softmaxRatio_arithMean_le_one (y := y) (x := x) hx
    · calc
        1 = ∏ i, z i ^ x i := hprod_eq_one.symm
        _ ≤ ∑ i, x i * z i := hgeom_le
  have hgeom_eq :
      ∏ i, z i ^ x i = ∑ i, x i * z i := by
    rw [hprod_eq_one, harith_eq_one]
  have hz_eq_one : ∀ i : Fin n, x i ≠ 0 → z i = 1 := by
    intro i hxi
    have hconst :=
      (Real.geom_mean_eq_arith_mean_weighted_iff_of_nonneg' (s := Finset.univ) x z
        (fun j _ ↦ hx.1 j) hx.2 hz_nonneg).mp hgeom_eq i (by simp) hxi
    simpa [z, harith_eq_one] using hconst
  have hx_nonzero : ∀ i : Fin n, x i ≠ 0 := by
    intro i
    by_contra hxi
    have harith_lt : ∑ j, x j * z j < 1 := by
      let s : Finset (Fin n) := Finset.univ.erase i
      have hsum_erase_raw :
          s.sum (fun j ↦ x j * z j) + x i * z i = ∑ j, x j * z j := by
        dsimp [s]
        simpa using
          (Finset.sum_erase_add (s := Finset.univ) (f := fun j ↦ x j * z j) i (Finset.mem_univ i))
      have hsum_erase : (∑ j, x j * z j) = s.sum (fun j ↦ x j * z j) := by
        rw [← hsum_erase_raw]
        simp [z, hxi]
      have hsoft_sum_raw :
          s.sum (fun j ↦ softmax_point y j) + softmax_point y i = ∑ j, softmax_point y j := by
        dsimp [s]
        simpa using
          (Finset.sum_erase_add (s := Finset.univ) (f := fun j ↦ softmax_point y j) i
            (Finset.mem_univ i))
      calc
        ∑ j, x j * z j = s.sum (fun j ↦ x j * z j) := hsum_erase
        _ ≤ s.sum (fun j ↦ softmax_point y j) := by
          refine Finset.sum_le_sum ?_
          intro j hj
          by_cases hxj : x j = 0
          · simp [z, hxj, le_of_lt (softmax_point_pos y j)]
          · simpa [hterm_eq j hxj]
        _ < 1 := by
          calc
            s.sum (fun j ↦ softmax_point y j)
                < s.sum (fun j ↦ softmax_point y j) + softmax_point y i := by
                    linarith [softmax_point_pos y i]
            _ = ∑ j, softmax_point y j := by
                  exact hsoft_sum_raw
            _ = 1 := @sum_softmax_point n (neZero_of_mem_stdSimplex hx) y
    have : ¬ ((∑ j, x j * z j) < 1) := by
      simpa [harith_eq_one]
    exact this harith_lt
  -- Every coordinate has positive weight, so the AM-GM equality condition forces each ratio to be `1`.
  ext i
  have hxi : x i ≠ 0 := hx_nonzero i
  have hcoord : softmax_point y i = x i := by
    have hcoord' : softmax_point y i = 1 * x i := by
      exact (div_eq_iff hxi).mp (by simpa [z] using hz_eq_one i hxi)
    simpa using hcoord'
  exact hcoord.symm

/-- Any minimizer of `entropy_linear_objective y` on `stdSimplex ℝ (Fin n)` has strictly positive
coordinates. -/
theorem isMinOn_stdSimplex_entropyLinearObjective_pos
    (y xstar : Fin n → ℝ)
    (hxstar_mem : xstar ∈ standardSimplex ℝ (Fin n))
    (hmin : IsMinOn (entropy_linear_objective y) (standardSimplex ℝ (Fin n)) xstar) :
    ∀ i, 0 < xstar i := by
  have hsoft_mem : softmax_point y ∈ standardSimplex ℝ (Fin n) :=
    @softmax_point_mem_stdSimplex n (neZero_of_mem_stdSimplex hxstar_mem) y
  have hsoft_le :
      entropy_linear_objective y (softmax_point y) ≤ entropy_linear_objective y xstar :=
    entropyLinearObjective_softmax_le (y := y) (x := xstar) hxstar_mem
  have hmin' := isMinOn_iff.mp hmin
  have hxstar_le :
      entropy_linear_objective y xstar ≤ entropy_linear_objective y (softmax_point y) :=
    hmin' _ hsoft_mem
  have hsoft_eq : xstar = softmax_point y :=
    softmax_eq_of_objective_eq (y := y) (x := xstar)
      hxstar_mem (le_antisymm hxstar_le hsoft_le)
  -- Identify the minimizer with the softmax point, then read off coordinate positivity.
  intro i
  simpa [hsoft_eq] using softmax_point_pos y i

/-- Every minimizer of the entropy-linear objective on the standard simplex equals the softmax
point. -/
theorem softmax_eq_of_min
    (y xstar : Fin n → ℝ)
    (hxstar_mem : xstar ∈ standardSimplex ℝ (Fin n))
    (hmin : IsMinOn (entropy_linear_objective y) (standardSimplex ℝ (Fin n)) xstar) :
    xstar = softmax_point y := by
  have hsoft_mem : softmax_point y ∈ standardSimplex ℝ (Fin n) :=
    @softmax_point_mem_stdSimplex n (neZero_of_mem_stdSimplex hxstar_mem) y
  have hsoft_le :
      entropy_linear_objective y (softmax_point y) ≤ entropy_linear_objective y xstar :=
    entropyLinearObjective_softmax_le (y := y) (x := xstar) hxstar_mem
  have hmin' := isMinOn_iff.mp hmin
  have hxstar_le :
      entropy_linear_objective y xstar ≤ entropy_linear_objective y (softmax_point y) :=
    hmin' _ hsoft_mem
  exact softmax_eq_of_objective_eq (y := y) (x := xstar)
    hxstar_mem (le_antisymm hxstar_le hsoft_le)

/-- In positive dimension, the softmax point lies in the standard simplex and its
exponential normalizer is positive. -/
theorem softmax_point_mem_stdSimplex_and_sum_exp_pos {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    softmax_point y ∈ stdSimplex ℝ (Fin n) ∧ 0 < ∑ j, Real.exp (y j) := by
  refine ⟨@softmax_point_mem_stdSimplex n ⟨Nat.ne_of_gt hn⟩ y, ?_⟩
  exact Finset.sum_pos (fun j _ => Real.exp_pos (y j))
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- For a nonnegative weight, the weighted exponential with the logarithm of the
weight subtracted from its exponent is at most the unweighted exponential. -/
lemma Real.mul_exp_sub_log_le_exp {ξ a : ℝ} (hξ : 0 ≤ ξ) :
    ξ * Real.exp (a - Real.log ξ) ≤ Real.exp a := by
  by_cases hξ0 : ξ = 0
  · simpa [hξ0] using (le_of_lt (Real.exp_pos a))
  · have hξpos : 0 < ξ := lt_of_le_of_ne hξ (Ne.symm hξ0)
    have hrewrite : ξ * Real.exp (a - Real.log ξ) = Real.exp a := by
      calc
        ξ * Real.exp (a - Real.log ξ)
            = ξ * (Real.exp a / Real.exp (Real.log ξ)) := by simp [Real.exp_sub]
        _ = ξ * (Real.exp a / ξ) := by simp [Real.exp_log hξpos]
        _ = Real.exp a := by
            field_simp [hξ0]
    simp [hrewrite]

/-- On the simplex in positive dimension, the linear payoff minus the sum of
`ξ j * log (ξ j)` is bounded above by log-sum-exp, including at zero coordinates. -/
lemma entropy_payoff_le_log_sum_exp {n : Nat} (hn : 0 < n) (ξ : Fin n → ℝ)
    (hξ : 0 ≤ ξ) (hsum : ∑ j, ξ j = (1 : ℝ)) (xStar : Fin n → ℝ) :
    dotProduct ξ xStar - ∑ j, ξ j * Real.log (ξ j) ≤
      Real.log (∑ j, Real.exp (xStar j)) := by
  classical
  have hξ' : ∀ j, 0 ≤ ξ j := by
    simpa [Pi.le_def] using hξ
  have hconv : ConvexOn ℝ (Set.univ : Set ℝ) Real.exp := convexOn_exp
  have hJensen :
      Real.exp (∑ j, ξ j * (xStar j - Real.log (ξ j))) ≤
        ∑ j, ξ j * Real.exp (xStar j - Real.log (ξ j)) := by
    have h0 : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ ξ j := by
      intro j hj
      exact hξ' j
    have h1 : ∑ j ∈ (Finset.univ : Finset (Fin n)), ξ j = 1 := by
      simpa using hsum
    have hmem :
        ∀ j ∈ (Finset.univ : Finset (Fin n)),
          (xStar j - Real.log (ξ j)) ∈ (Set.univ : Set ℝ) := by
      intro j hj
      exact Set.mem_univ _
    have hJ := ConvexOn.map_sum_le (t := (Finset.univ : Finset (Fin n)))
      (w := ξ) (p := fun j => xStar j - Real.log (ξ j)) hconv h0 h1 hmem
    simpa [smul_eq_mul] using hJ
  have hsum_exp :
      ∑ j, ξ j * Real.exp (xStar j - Real.log (ξ j)) ≤
        ∑ j, Real.exp (xStar j) := by
    refine Finset.sum_le_sum ?_
    intro j hj
    exact Real.mul_exp_sub_log_le_exp (ξ := ξ j) (a := xStar j) (hξ := hξ' j)
  have hle_exp :
      Real.exp (∑ j, ξ j * (xStar j - Real.log (ξ j))) ≤
        ∑ j, Real.exp (xStar j) :=
    le_trans hJensen hsum_exp
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    exact ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  have hpos : 0 < ∑ j, Real.exp (xStar j) := by
    have hpos' : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 < Real.exp (xStar j) := by
      intro j hj
      exact Real.exp_pos _
    have hsum_pos : 0 < ∑ j ∈ (Finset.univ : Finset (Fin n)), Real.exp (xStar j) :=
      Finset.sum_pos hpos' hne
    simpa using hsum_pos
  have hlog := (Real.le_log_iff_exp_le hpos).2 hle_exp
  have hsum_eq :
      dotProduct ξ xStar - ∑ j, ξ j * Real.log (ξ j) =
        ∑ j, ξ j * (xStar j - Real.log (ξ j)) := by
    calc
      dotProduct ξ xStar - ∑ j, ξ j * Real.log (ξ j) =
          (∑ j, ξ j * xStar j) - ∑ j, ξ j * Real.log (ξ j) := by
        simp [dotProduct]
      _ = ∑ j, (ξ j * xStar j - ξ j * Real.log (ξ j)) := by
        symm
        simp [Finset.sum_sub_distrib]
      _ = ∑ j, ξ j * (xStar j - Real.log (ξ j)) := by
        simp [mul_sub]
  simpa [hsum_eq] using hlog

/-- In positive dimension, the real entropy payoff attains log-sum-exp at the
softmax point. -/
theorem entropy_payoff_softmax_eq_log_sum_exp {n : ℕ} (hn : 0 < n) (y : Fin n → ℝ) :
    dotProduct (softmax_point y) y -
      ∑ j, softmax_point y j * Real.log (softmax_point y j) =
      Real.log (∑ j, Real.exp (y j)) := by
  have h := @entropyLinearObjective_softmax_eq_negLogSumExp n ⟨Nat.ne_of_gt hn⟩ y
  simpa [entropy_linear_objective, dotProduct, neg_sub, mul_comm] using congrArg Neg.neg h

end
