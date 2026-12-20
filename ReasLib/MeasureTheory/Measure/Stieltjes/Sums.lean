/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.Floor

/-!
# Stieltjes measures of summatory functions

For a nonnegative sequence, the Stieltjes measure of its partial sums
is atomic. On every left half-line only finitely many terms can contribute.
Consequently the integral against this restriction is an exact finite sum,
even for test functions without any continuity assumptions.
-/

@[expose] public section

noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace StieltjesFunction

variable {a : ℕ → ℝ}

/-- Right-continuous partial sums indexed by the positive integers. -/
def ofNatSum (a : ℕ → ℝ) (ha : 0 ≤ a) : StieltjesFunction ℝ where
  toFun x := ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n
  mono' _ _ h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Ioc_subset_Ioc_right (Nat.floor_mono h)) (fun i _ _ ↦ ha i)
  right_continuous' x := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ico_mem_nhdsGE (Nat.lt_floor_add_one x)] with y hy
    have h : ⌊y⌋₊ = ⌊x⌋₊ := le_antisymm
      (Nat.lt_succ_iff.mp <| Nat.floor_lt' (Nat.succ_ne_zero _) |>.mpr (by simpa using hy.2))
      (Nat.floor_mono hy.1)
    rw [h]

variable (ha : 0 ≤ a)

theorem measure_Iic_ofNatSum (x : ℝ) :
    (ofNatSum a ha).measure (Iic x) = ENNReal.ofReal (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n) := by
  have h : Tendsto (ofNatSum a ha) atBot (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_le_atBot 0] with t ht
    simp [ofNatSum, Nat.floor_of_nonpos ht]
  rw [measure_Iic _ h, sub_zero]
  rfl

theorem restrict_Iic_ofNatSum (x : ℝ) :
    (ofNatSum a ha).measure.restrict (Iic x) =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ENNReal.ofReal (a n) • Measure.dirac (n : ℝ) := by
  have : IsFiniteMeasure ((ofNatSum a ha).measure.restrict (Iic x)) :=
    isFiniteMeasure_restrict.mpr (by rw [measure_Iic_ofNatSum]; exact ENNReal.ofReal_ne_top)
  refine Measure.ext_of_Iic _ _ fun y ↦ ?_
  rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic, measure_Iic_ofNatSum]
  have hs : Finset.Ioc 0 ⌊min y x⌋₊ =
      (Finset.Ioc 0 ⌊x⌋₊).filter (fun n : ℕ ↦ (n : ℝ) ≤ y) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    by_cases hn : 0 < n
    · simp [hn, Nat.le_floor_iff' hn.ne', and_comm]
    · simp [hn]
  rw [hs, ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ ha n), Finset.sum_filter,
    Measure.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Measure.smul_apply, Measure.dirac_apply' _ measurableSet_Iic, Set.indicator]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem integral_Iic_ofNatSum (f : ℝ → E) (x : ℝ) :
    ∫ t in Iic x, f t ∂(ofNatSum a ha).measure =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, a n • f n := by
  rw [restrict_Iic_ofNatSum, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ha n)]
  · exact fun n _ ↦ (integrable_dirac enorm_lt_top).smul_measure ENNReal.ofReal_ne_top

theorem integral_Icc_ofNatSum (f : ℝ → E) (c x : ℝ) :
    ∫ t in Icc c x, f t ∂(ofNatSum a ha).measure =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊ with c ≤ Nat.cast n, a n • f n := by
  rw [← Ici_inter_Iic, ← Measure.restrict_restrict measurableSet_Ici,
    ← integral_indicator measurableSet_Ici, integral_Iic_ofNatSum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [Set.indicator]

end StieltjesFunction
