/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Countable decompositions of lower integrals

The lower integral of a weight on the fibers of a measurable natural-valued map is
the sum of the weights times the fiber measures. On the positive real half-line,
the lower integral splits over consecutive half-open unit intervals.

The module also interchanges the lower integral with a series of almost-everywhere
nonnegative integrable real functions and bounds the lower integral of an
extended-natural count by the sum of the outer measures of its strict tails.
-/

public section

open scoped MeasureTheory BigOperators ENNReal Function

namespace MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The nonnegative integral of a weight composed with a measurable natural-valued index is the
sum of the weights multiplied by the measures of the corresponding singleton fibers. -/
lemma lintegral_comp_nat_eq_tsum_measure_fibers (B : ℕ → Set Ω) (K : Ω → ℕ)
    (hKmeas : Measurable K) (hKfib : ∀ n : ℕ, Set.preimage K {n} = B n) (w : ℕ → ENNReal) :
    ∫⁻ x, w (K x) ∂μ = ∑' n, μ (B n) * w n := by
  -- First move the integral to the pushforward measure on `ℕ`, then expand it over singletons.
  erw [lintegral_comp measurable_from_nat hKmeas]
  rw [lintegral_countable']
  congr with n
  rw [Measure.map_apply hKmeas (by simp), hKfib n, mul_comm]

/-- The nonnegative integral of any function on `(0, ∞)` is the sum of its integrals over
the disjoint unit intervals `(n, n + 1]`. No measurability assumption is required. -/
lemma lintegral_Ioi_eq_tsum_lintegral_Ioc_nat (g : ℝ → ℝ≥0∞) :
    ∫⁻ t in Set.Ioi (0 : ℝ), g t ∂volume =
      ∑' n : ℕ, ∫⁻ t in Set.Ioc (n : ℝ) (n + 1), g t ∂volume := by
  have h_union : (⋃ n : ℕ, Set.Ioc (n : ℝ) (n + 1)) = Set.Ioi (0 : ℝ) := by
    ext x
    constructor
    · intro hx
      rcases Set.mem_iUnion.mp hx with ⟨n, hn⟩
      exact lt_of_le_of_lt (by exact_mod_cast Nat.zero_le n) hn.1
    · intro hx
      let N : ℕ := Nat.ceil x
      have hN : 1 ≤ N := by
        simpa [N] using (Nat.one_le_ceil_iff.mpr hx)
      refine Set.mem_iUnion.mpr ⟨N - 1, ?_⟩
      constructor
      · -- The left endpoint is strictly smaller because `N = ⌈x⌉`.
        have hceil : (N - 1 : ℕ) + 1 ≤ Nat.ceil x := by
          simp [N, Nat.sub_add_cancel hN]
        exact (Nat.add_one_le_ceil_iff.mp hceil)
      · -- The right endpoint bounds `x` from above by the defining property of the ceiling.
        have hcast : (((N - 1 : ℕ) : ℝ) + 1) = N := by
          exact_mod_cast (Nat.sub_add_cancel hN)
        calc
          x ≤ Nat.ceil x := by exact Nat.le_ceil x
          _ = (((N - 1 : ℕ) : ℝ) + 1) := by
                simpa [N] using hcast.symm
  have h_disjoint : Pairwise (Disjoint on fun n : ℕ => Set.Ioc (n : ℝ) (n + 1)) := by
    intro m n hmn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · have hle : m + 1 ≤ n := Nat.succ_le_of_lt hlt
      exact Set.Ioc_disjoint_Ioc_of_le (by exact_mod_cast hle)
    · have hle : n + 1 ≤ m := Nat.succ_le_of_lt hgt
      exact (Set.Ioc_disjoint_Ioc_of_le (by exact_mod_cast hle)).symm
  -- Rewrite the integral over `(0, ∞)` as the sum over the disjoint unit intervals.
  rw [← h_union]
  simpa using (MeasureTheory.lintegral_iUnion (fun n : ℕ => measurableSet_Ioc) h_disjoint g)

/-- For a sequence of integrable real functions that are nonnegative almost everywhere,
the lower integral of the pointwise series of their `ENNReal` images equals the series
of their Bochner integrals coerced by `ENNReal.ofReal`. The sum may be infinite. -/
theorem lintegral_tsum_ofReal_eq_tsum_ofReal_integral {X : ℕ → Ω → ℝ}
    (hX_int : ∀ n, Integrable (X n) μ) (hX_nonneg : ∀ n, 0 ≤ᵐ[μ] X n) :
    ∫⁻ ω, ∑' n, ENNReal.ofReal (X n ω) ∂μ = ∑' n, ENNReal.ofReal (∫ ω, X n ω ∂μ) := by
  rw [lintegral_tsum fun n ↦ (hX_int n).1.aemeasurable.ennreal_ofReal]
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (hX_int _) (hX_nonneg _)]

/-- An extended natural is the sum of the indicators
of all strict natural lower bounds. -/
private lemma enatToENNReal_eq_tsum_lt (a : ℕ∞) :
    (a : ℝ≥0∞) = ∑' t : ℕ, if (t : ℕ∞) < a then 1 else 0 := by
  cases a using ENat.recTopCoe with
  | top =>
      simp only [ENat.toENNReal_top, ENat.natCast_lt_top, ite_true]
      exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
  | coe a =>
      simp only [ENat.toENNReal_coe, ENat.natCast_lt_natCast]
      calc
        (a : ℝ≥0∞) = ∑ t ∈ Finset.range a, (1 : ℝ≥0∞) := by
          rw [Finset.sum_const, nsmul_one, Finset.card_range]
        _ = ∑' t : ℕ, if t < a then 1 else 0 := by
          rw [tsum_eq_sum (s := Finset.range a)]
          · apply Finset.sum_congr rfl
            intro t ht
            rw [ite_eq_left (Finset.mem_range.mp ht)]
          · intro t ht
            rw [ite_eq_right]
            simpa only [Finset.mem_range] using ht

/-- For any measure and any extended-natural-valued function, the lower integral of the
function is bounded by the sum of the outer measures of its strict natural tails. -/
theorem lintegral_enat_le_tsum_measure_lt (count : Ω → ℕ∞) :
    ∫⁻ ω, (count ω : ℝ≥0∞) ∂μ ≤
      ∑' t : ℕ, μ {ω | (t : ℕ∞) < count ω} := by
  have hpoint (ω : Ω) : (count ω : ℝ≥0∞) ≤
      ∑' t : ℕ,
        (toMeasurable μ {ω | (t : ℕ∞) < count ω}).indicator
          (fun _ ↦ 1) ω := by
    rw [enatToENNReal_eq_tsum_lt]
    apply ENNReal.tsum_le_tsum
    intro t
    by_cases ht : (t : ℕ∞) < count ω
    · have hmem : ω ∈
          toMeasurable μ {ω | (t : ℕ∞) < count ω} :=
        subset_toMeasurable μ _ ht
      simp only [ht, ite_true, Set.indicator_of_mem hmem]
      exact le_rfl
    · simp only [ht, ite_false, zero_le]
  calc
    (∫⁻ ω, (count ω : ℝ≥0∞) ∂μ) ≤
        ∫⁻ ω, ∑' t : ℕ,
          (toMeasurable μ {ω | (t : ℕ∞) < count ω}).indicator
            (fun _ ↦ 1) ω ∂μ := lintegral_mono hpoint
    _ = ∑' t : ℕ, ∫⁻ ω,
        (toMeasurable μ {ω | (t : ℕ∞) < count ω}).indicator
          (fun _ ↦ 1) ω ∂μ := by
      rw [lintegral_tsum]
      intro t
      exact (measurable_const.indicator
        (measurableSet_toMeasurable μ _)).aemeasurable
    _ = ∑' t : ℕ, μ {ω | (t : ℕ∞) < count ω} := by
      apply tsum_congr
      intro t
      calc
        (∫⁻ ω,
            (toMeasurable μ {ω | (t : ℕ∞) < count ω}).indicator
              (fun _ ↦ 1) ω ∂μ) =
            μ (toMeasurable μ {ω | (t : ℕ∞) < count ω}) :=
          lintegral_indicator_one (measurableSet_toMeasurable μ _)
        _ = μ {ω | (t : ℕ∞) < count ω} := measure_toMeasurable _

end MeasureTheory
