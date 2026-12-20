/-
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.Integral.Countable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-!
# Integration of summatory functions

A series of weighted indicators of intervals `(0, t i]` integrates termwise when
the interval lengths times the norms of the weights are summable. For lengths
`x / n²` the series reduces pointwise to a finite sum. A separate identity
expresses the error of sampling an integrable function at the integers using
the deviations from its midpoint values.
-/

public section

open Finset MeasureTheory

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integrating a series of weighted indicators computes the sum of the weights
times the lengths of their intervals. No disjointness is required. -/
theorem integrable_hasSum_indicator_Ioc {ι : Type*} [Countable ι]
    (c : ι → E) {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) (hs : Summable fun i ↦ t i * ‖c i‖) :
    let f u := ∑' i, (Set.Ioc 0 (t i)).indicator (fun _ ↦ c i) u
    Integrable f ∧ HasSum (fun i ↦ t i • c i) (∫ u, f u) := by
  let F i := (Set.Ioc 0 (t i)).indicator (fun _ ↦ c i)
  have hi (i) : Integrable (F i) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have hn (i) : ∫ u, ‖F i u‖ = t i * ‖c i‖ := by
    have he : (fun u ↦ ‖F i u‖) = (Set.Ioc 0 (t i)).indicator (fun _ ↦ ‖c i‖) := by
      funext u
      by_cases hu : u ∈ Set.Ioc 0 (t i) <;> simp [F, hu]
    rw [he, integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc, sub_zero,
      max_eq_left (ht i), smul_eq_mul]
  have hsum : Summable fun i ↦ ∫ u, ‖F i u‖ := by simpa only [hn] using hs
  refine ⟨integrable_tsum_of_summable_integral_norm F hi hsum, ?_⟩
  refine (hasSum_integral_of_summable_integral_norm hi hsum).congr_fun fun i ↦ ?_
  unfold F
  rw [integral_indicator_const _ measurableSet_Ioc,
    Real.volume_real_Ioc, sub_zero, max_eq_left (ht i)]

/-- For the reciprocal-square cutoffs, membership can be read either as a
bound on the integration variable or as a bound on the summation index. -/
theorem mem_Ioc_div_sq_iff {x u : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    u ∈ Set.Ioc 0 (x / (n : ℝ) ^ 2) ↔ n ∈ Finset.Ioc 0 ⌊Real.sqrt (x / u)⌋₊ := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  rcases le_or_gt u 0 with hu | hu
  · simp [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonneg_of_nonpos hx hu), hu.not_gt]
  rw [Set.mem_Ioc, Finset.mem_Ioc, and_iff_right hu, and_iff_right hn,
    Nat.le_floor_iff (Real.sqrt_nonneg _), Real.le_sqrt (by positivity) (by positivity),
    le_div_iff₀ (by positivity), le_div_iff₀ hu, mul_comm]

/-- The reciprocal-square cutoff has support in `(0, x]`. -/
theorem sum_sqrt_div_eq_zero_of_notMem_Ioc {A : Type*} [AddCommMonoid A]
    {x u : ℝ} (hx : 0 ≤ x) (c : ℕ → A) (hu : u ∉ Set.Ioc 0 x) :
    ∑ n ∈ Finset.Ioc 0 ⌊Real.sqrt (x / u)⌋₊, c n = 0 := by
  refine sum_eq_zero fun n hn ↦ False.elim (hu ?_)
  have h := (mem_Ioc_div_sq_iff hx n).mpr hn
  exact ⟨h.1, h.2.trans (div_le_self hx (one_le_pow₀
    (Nat.one_le_cast.mpr (mem_Ioc.mp hn).1)))⟩

/-- The integral of a partial sum with cutoff `√(x / u)` gives the
reciprocal-square series scaled by `x`. -/
theorem integrable_hasSum_sqrt_div {x : ℝ} (hx : 0 ≤ x) (c : ℕ → E)
    (hs : Summable fun n : ℕ ↦ ‖c n‖ / (n : ℝ) ^ 2) :
    let f u := ∑ n ∈ Finset.Ioc 0 ⌊Real.sqrt (x / u)⌋₊, c n
    Integrable f ∧ HasSum (fun n : ℕ ↦ (x / (n : ℝ) ^ 2) • c n) (∫ u, f u) := by
  let t : ℕ → ℝ := fun n ↦ x / (n : ℝ) ^ 2
  have h : Summable fun n ↦ t n * ‖c n‖ :=
    (hs.mul_left x).congr (fun n ↦ by dsimp [t]; ring)
  have he (u : ℝ) : (∑' n, (Set.Ioc 0 (t n)).indicator (fun _ ↦ c n) u) =
      ∑ n ∈ Finset.Ioc 0 ⌊Real.sqrt (x / u)⌋₊, c n := by
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊Real.sqrt (x / u)⌋₊)]
    · exact sum_congr rfl fun n hn ↦ Set.indicator_of_mem ((mem_Ioc_div_sq_iff hx n).mpr hn) _
    · exact fun n hn ↦ Set.indicator_of_notMem (mt (mem_Ioc_div_sq_iff hx n).mp hn) _
  simpa only [he] using integrable_hasSum_indicator_Ioc c (t := t)
    (fun n ↦ div_nonneg hx (sq_nonneg _)) h

end MeasureTheory

namespace intervalIntegral

/-- The sum minus the integral is a short initial discrepancy and a sum of
midpoint errors. The last cell extends beyond `x` so the formula still holds
when `K > x` or `x` lies in the right half of a cell. -/
theorem sum_sub_integral_eq_sum_midpoint_error {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {x : ℝ} (hx : 0 ≤ x)
    (hf : Integrable f) (hz : ∀ u ∉ Set.Ioc 0 x, f u = 0) (K : ℕ) :
    (∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, f k) - (∫ u, f u) =
      (∑ k ∈ range (K + 1), f k) - (∫ u in 0..(K + 1/2), f u) -
        ∑ k ∈ Finset.Ico (K + 1) (⌊x⌋₊ + 2), ∫ u in (k - 1/2)..(k + 1/2), f u - f k := by
  let N := max (K + 1) (⌊x⌋₊ + 2)
  have hK : K + 1 ≤ N := le_max_left _ _
  have hN : ⌊x⌋₊ + 2 ≤ N := le_max_right _ _
  have hxN : x ≤ (N : ℝ) - 1 / 2 := by
    have h : (⌊x⌋₊ : ℝ) + 2 ≤ N := by exact_mod_cast hN
    linarith [Nat.lt_floor_add_one x]
  have hs : ∑ k ∈ Finset.Ioc 0 ⌊x⌋₊, f k = ∑ k ∈ range N, f k := by
    refine sum_subset (fun k hk ↦ mem_range.mpr ?_) fun k _ hk ↦ hz k ?_
    · have := (mem_Ioc.mp hk).2
      omega
    · exact fun h ↦ hk (mem_Ioc.mpr ⟨Nat.cast_pos.mp h.1, Nat.le_floor h.2⟩)
  have hI : Finset.Ico (K + 1) (⌊x⌋₊ + 2) = Finset.Ico (K + 1) N := by
    ext k
    simp only [mem_Ico, N]
    omega
  have hc : ∑ k ∈ Finset.Ico (K + 1) N, ∫ u in (k - 1/2)..(k + 1/2), f u =
      ∫ u in (K + 1/2)..(N - 1/2), f u := by
    have he (k : ℕ) : ((k + 1 : ℕ) : ℝ) - 1/2 = k + 1/2 := by push_cast; ring
    simpa only [he] using sum_integral_adjacent_intervals_Ico
      (a := fun k ↦ (k : ℝ) - 1/2) hK (fun _ _ ↦ hf.intervalIntegrable)
  have hi : ((∫ u in 0..(K + 1/2), f u) + ∫ u in (K + 1/2)..(N - 1/2), f u) =
      ∫ u, f u := by
    rw [integral_add_adjacent_intervals hf.intervalIntegrable hf.intervalIntegrable,
      integral_of_le (hx.trans hxN)]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      fun u hu ↦ hz u (fun h ↦ hu ⟨h.1, h.2.trans hxN⟩)
  have hd (k : ℕ) : (∫ u in (k - 1/2)..(k + 1/2), f u - f k) =
      (∫ u in (k - 1/2)..(k + 1/2), f u) - f k := by
    rw [integral_sub hf.intervalIntegrable intervalIntegrable_const, integral_const,
      show (k : ℝ) + 1/2 - (k - 1/2) = 1 by ring, one_smul]
  simp only [hd, hI, sum_sub_distrib, hc, hs]
  rw [← sum_range_add_sum_Ico (fun k : ℕ ↦ f k) hK, ← hi]
  abel

end intervalIntegral
