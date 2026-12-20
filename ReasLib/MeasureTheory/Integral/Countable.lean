/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.MeasureTheory.Group.Integral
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

section Series

variable {ι F : Type*} [Countable ι] [NormedAddCommGroup F] {f : ι → Ω → F}

omit [Countable ι] in
/-- Domination of all finite sums gives absolute summability after integration,
including for uncountable index sets. -/
theorem summable_integral_norm_and_tsum_le_of_finset {g : Ω → ℝ}
    (hf : ∀ i, Integrable (f i) μ) (hg : Integrable g μ)
    (h : ∀ s : Finset ι, ∀ᵐ x ∂μ, ∑ i ∈ s, ‖f i x‖ ≤ g x) :
    Summable (fun i => ∫ x, ‖f i x‖ ∂μ) ∧
      ∑' i, ∫ x, ‖f i x‖ ∂μ ≤ ∫ x, g x ∂μ := by
  have hs (s : Finset ι) : ∑ i ∈ s, ∫ x, ‖f i x‖ ∂μ ≤ ∫ x, g x ∂μ := by
    have hi : ∀ i ∈ s, Integrable (fun x => ‖f i x‖) μ := fun i _ => (hf i).norm
    rw [← integral_finsetSum s hi]
    exact integral_mono_ae (integrable_finsetSum s hi) hg (h s)
  have hsum := summable_of_sum_le
    (fun i => integral_nonneg (μ := μ) (fun x => norm_nonneg (f i x))) hs
  exact ⟨hsum, hsum.tsum_le_of_sum_le hs⟩

/-- The absolute Tonelli criterion in both its extended and its real form. -/
theorem lintegral_tsum_enorm_lt_top_iff (hm : ∀ i, AEStronglyMeasurable (f i) μ) :
    (∫⁻ x, ∑' i, ‖f i x‖ₑ ∂μ) < ∞ ↔
      (∀ i, Integrable (f i) μ) ∧ Summable (fun i => ∫ x, ‖f i x‖ ∂μ) := by
  rw [lintegral_tsum (fun i => (hm i).enorm)]
  have he (hi : ∀ i, Integrable (f i) μ) :
      (∑' i, ∫⁻ x, ‖f i x‖ₑ ∂μ) < ∞ ↔ Summable (fun i => ∫ x, ‖f i x‖ ∂μ) := by
    have h := tsum_enorm_ne_top_iff_summable_norm (f := fun i => ∫ x, ‖f i x‖ ∂μ)
    simpa only [enorm_integral_norm_eq_lintegral_enorm (hi _),
      Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), lt_top_iff_ne_top] using h
  constructor
  · intro h
    have hi : ∀ i, Integrable (f i) μ := fun i =>
      ⟨hm i, lt_of_le_of_lt (ENNReal.le_tsum (f := fun j => ∫⁻ x, ‖f j x‖ₑ ∂μ) i) h⟩
    exact ⟨hi, (he hi).mp h⟩
  · exact fun h => (he h.1).mpr h.2

/-- Absolute summability in L¹ gives an integrable pointwise sum, with the
same almost everywhere representative as the sum in L¹. -/
theorem integrable_tsum_of_summable_integral_norm [CompleteSpace F]
    (f : ι → Ω → F) (hf : ∀ i, Integrable (f i) μ)
    (hs : Summable (fun i => ∫ x, ‖f i x‖ ∂μ)) :
    Integrable (fun x => ∑' i, f i x) μ := by
  let u : ι → Lp F 1 μ := fun i => (hf i).toL1 (f i)
  have hnorm (i : ι) : ‖u i‖ = ∫ x, ‖f i x‖ ∂μ := by
    rw [show u i = (hf i).toL1 (f i) from rfl,
      Integrable.norm_toL1_eq_lintegral_enorm,
      integral_norm_eq_lintegral_enorm (hf i).aestronglyMeasurable]
  have hsum : ∑' i, ‖u i‖ₑ ≠ ⊤ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr (by simpa only [hnorm] using hs)
  have heq : (fun x => (∑' i, u i) x) =ᵐ[μ] (fun x => ∑' i, f i x) := by
    filter_upwards [Lp.coeFn_tsum hsum, ae_all_iff.mpr (fun i => (hf i).coeFn_toL1)] with x hx hi
    rw [hx]
    exact tsum_congr fun i => hi i
  exact (memLp_one_iff_integrable.mp (Lp.memLp (∑' i, u i))).congr heq

/-- A single bound on the integrated series of norms controls the sum and
interchanges summation with the Bochner integral. -/
theorem integrable_tsum_and_hasSum_integral [NormedSpace ℝ F] [CompleteSpace F]
    (hm : ∀ i, AEStronglyMeasurable (f i) μ)
    (h : (∫⁻ x, ∑' i, ‖f i x‖ₑ ∂μ) < ∞) :
    Integrable (fun x => ∑' i, f i x) μ ∧
      HasSum (fun i => ∫ x, f i x ∂μ) (∫ x, ∑' i, f i x ∂μ) := by
  obtain ⟨hi, hs⟩ := (lintegral_tsum_enorm_lt_top_iff hm).mp h
  exact ⟨integrable_tsum_of_summable_integral_norm f hi hs,
    hasSum_integral_of_summable_integral_norm hi hs⟩

/-- A summable family of integrable majorants controls the integral of
the absolute series, even before a target for that series is chosen. -/
theorem lintegral_tsum_enorm_lt_top_of_dominated {g : ι → Ω → ℝ}
    (hm : ∀ i, AEStronglyMeasurable (f i) μ) (hg : ∀ i, Integrable (g i) μ)
    (hs : Summable (fun i ↦ ∫ x, g i x ∂μ))
    (h : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ g i x) :
    (∫⁻ x, ∑' i, ‖f i x‖ₑ ∂μ) < ∞ := by
  have hi : ∀ i, Integrable (f i) μ := fun i ↦ (hg i).mono' (hm i) (h i)
  refine (lintegral_tsum_enorm_lt_top_iff hm).mpr ⟨hi, ?_⟩
  exact Summable.of_nonneg_of_le (fun i ↦ integral_nonneg (fun x ↦ norm_nonneg (f i x)))
    (fun i ↦ integral_mono_ae (hi i).norm (hg i) (h i)) hs

/-- Two translates of the same integrable profile can be centred independently
for each term. Right invariance makes their integrals independent of the centres. -/
theorem integrable_hasSum_integral_of_translates [NormedSpace ℝ F] [CompleteSpace F]
    [AddGroup Ω] [MeasurableAdd Ω] [μ.IsAddRightInvariant]
    {g : Ω → ℝ} {c : ι → ℝ} {a b : ι → Ω} {u : Ω → F}
    (hm : ∀ i, AEStronglyMeasurable (f i) μ) (hc : Summable c) (hg : Integrable g μ)
    (h : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ c i * (g (x - a i) + g (x - b i)))
    (hu : ∀ x, HasSum (fun i ↦ f i x) (u x)) :
    Integrable u μ ∧ HasSum (fun i ↦ ∫ x, f i x ∂μ) (∫ x, u x ∂μ) := by
  have hgi (i : ι) := (hg.comp_sub_right (a i)).add (hg.comp_sub_right (b i))
  have hi := lintegral_tsum_enorm_lt_top_of_dominated hm
    (fun i ↦ (hgi i).const_mul (c i)) (by
      refine (hc.mul_right ((∫ x, g x ∂μ) + ∫ x, g x ∂μ)).congr fun i ↦ ?_
      simp only [Pi.add_apply, integral_const_mul]
      rw [integral_add (hg.comp_sub_right _) (hg.comp_sub_right _)]
      simp only [sub_eq_add_neg, integral_add_right_eq_self]) h
  simpa only [funext (fun x ↦ (hu x).tsum_eq)] using integrable_tsum_and_hasSum_integral hm hi

/-- A summable family of integrable majorants allows termwise Bochner integration.
The family being integrated only needs to be almost everywhere strongly measurable. -/
theorem hasSum_integral_of_dominated_series [NormedSpace ℝ F] [CompleteSpace F]
    {g : ι → Ω → ℝ}
    (hm : ∀ i, AEStronglyMeasurable (f i) μ) (hg : ∀ i, Integrable (g i) μ)
    (hs : Summable (fun i => ∫ x, g i x ∂μ))
    (h : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ g i x) :
    HasSum (fun i => ∫ x, f i x ∂μ) (∫ x, ∑' i, f i x ∂μ) :=
  (integrable_tsum_and_hasSum_integral hm
    (lintegral_tsum_enorm_lt_top_of_dominated hm hg hs h)).2

/-- Termwise integration for a series dominated by a summable sequence times
a single integrable function. -/
theorem hasSum_integral_of_norm_le_mul [NormedSpace ℝ F] [CompleteSpace F]
    {a : ι → ℝ} {g : Ω → ℝ} (hm : ∀ i, AEStronglyMeasurable (f i) μ)
    (ha : Summable a) (hg : Integrable g μ)
    (h : ∀ i, ∀ᵐ x ∂μ, ‖f i x‖ ≤ a i * g x) :
    HasSum (fun i => ∫ x, f i x ∂μ) (∫ x, ∑' i, f i x ∂μ) := by
  refine hasSum_integral_of_dominated_series hm (fun i => hg.const_mul (a i)) ?_ h
  simpa only [integral_const_mul] using ha.mul_right (∫ x, g x ∂μ)

end Series

end MeasureTheory
