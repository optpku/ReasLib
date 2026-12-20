/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.PartialSum
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Wald's identity for independent random counts

For an integrable natural-valued count independent of the entire sequence of
identically distributed integrable increments, the stopped sum is integrable
and its expectation is the mean count times the common mean increment.

With independent increments and square-integrable count and increments, the
Blackwell–Girshick formula gives the variance of the stopped sum. Its two
terms are the mean count times the common increment variance and the count
variance times the square of the common increment mean. The proofs compute
moments on the events where the count takes a fixed value and pass from
finite truncations to the full sum.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 5.
-/

public section

open MeasureTheory
open scoped BigOperators ProbabilityTheory

namespace ProbabilityTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Each deterministic one-based partial sum is integrable when the increments are identically
distributed and `X 1` is integrable. -/
theorem integrable_partialSum_shift (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P) (hX1_int : Integrable (X 1) P) :
    ∀ n, Integrable (partialSum (fun k ↦ X (k + 1)) n) P := by
  intro n
  induction n with
  | zero =>
      -- The empty partial sum is the zero random variable.
      rw [show partialSum (fun k ↦ X (k + 1)) 0 = (fun _ : Ω ↦ (0 : ℝ)) from by
        funext ω
        simp [partialSum]]
      exact integrable_const (0 : ℝ)
  | succ n ih =>
      -- Add the next increment, which is integrable by identical distribution.
      have hXn_int : Integrable (X (n + 1)) P := (hX_ident n).integrable_iff.mpr hX1_int
      refine (ih.add hXn_int).congr ?_
      filter_upwards with ω
      symm
      exact partialSum_shift_succ X n ω

/-- For identically distributed integrable increments, the expectation of the one-based partial
sum of length `n` is `n * 𝔼[X₁]`. -/
theorem integral_partialSum_shift (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P) (hX1_int : Integrable (X 1) P) :
    ∀ n, ∫ ω, partialSum (fun k ↦ X (k + 1)) n ω ∂P = (n : ℝ) * ∫ ω, X 1 ω ∂P := by
  intro n
  induction n with
  | zero =>
      -- The zeroth partial sum has zero expectation.
      simp [partialSum]
  | succ n ih =>
      have hSn_int : Integrable (partialSum (fun k ↦ X (k + 1)) n) P :=
        integrable_partialSum_shift P X hX_ident hX1_int n
      have hXn_int : Integrable (X (n + 1)) P := (hX_ident n).integrable_iff.mpr hX1_int
      -- Expand the next partial sum, then use linearity and identical distribution.
      calc
        ∫ ω, partialSum (fun k ↦ X (k + 1)) (n + 1) ω ∂P
            = ∫ ω, (partialSum (fun k ↦ X (k + 1)) n ω + X (n + 1) ω) ∂P := by
                rw [show (fun ω ↦ partialSum (fun k ↦ X (k + 1)) (n + 1) ω) =
                    (fun ω ↦ partialSum (fun k ↦ X (k + 1)) n ω + X (n + 1) ω) from by
                      funext ω
                      exact partialSum_shift_succ X n ω]
        _ = (∫ ω, partialSum (fun k ↦ X (k + 1)) n ω ∂P) + ∫ ω, X (n + 1) ω ∂P := by
              rw [integral_add hSn_int hXn_int]
        _ = (n : ℝ) * ∫ ω, X 1 ω ∂P + ∫ ω, X 1 ω ∂P := by
              rw [ih, (hX_ident n).integral_eq]
        _ = ((n + 1 : ℕ) : ℝ) * ∫ ω, X 1 ω ∂P := by
              rw [Nat.cast_add, Nat.cast_one]
              ring

/-- For identically distributed integrable increments, the expected absolute value of the one-based
partial sum of length `n` is at most `n * 𝔼[|X₁|]`. -/
theorem integral_abs_partialSum_shift_le (P : Measure Ω)
    [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P) (hX1_int : Integrable (X 1) P) :
    ∀ n, ∫ ω, |partialSum (fun k ↦ X (k + 1)) n ω| ∂P ≤ (n : ℝ) * ∫ ω, |X 1 ω| ∂P := by
  intro n
  induction n with
  | zero =>
      -- The empty partial sum has zero absolute expectation.
      simp [partialSum]
  | succ n ih =>
      have hSn_int : Integrable (partialSum (fun k ↦ X (k + 1)) n) P :=
        integrable_partialSum_shift P X hX_ident hX1_int n
      have hXn_int : Integrable (X (n + 1)) P := (hX_ident n).integrable_iff.mpr hX1_int
      have hpoint :
          ∀ᵐ ω ∂P,
            |partialSum (fun k ↦ X (k + 1)) (n + 1) ω| ≤
              |partialSum (fun k ↦ X (k + 1)) n ω| + |X (n + 1) ω| := by
        -- Pointwise, the triangle inequality controls the next partial sum.
        filter_upwards with ω
        rw [partialSum_shift_succ]
        exact abs_add_le _ _
      have h_abs_eq :
          ∫ ω, |X (n + 1) ω| ∂P = ∫ ω, |X 1 ω| ∂P := by
        simpa [Real.norm_eq_abs] using (hX_ident n).norm.integral_eq
      have hupper_int :
          Integrable (fun ω ↦ |partialSum (fun k ↦ X (k + 1)) n ω| + |X (n + 1) ω|) P :=
        hSn_int.abs.add hXn_int.abs
      -- Integrate the pointwise triangle inequality and identify the common absolute expectation.
      calc
        ∫ ω, |partialSum (fun k ↦ X (k + 1)) (n + 1) ω| ∂P
            ≤ ∫ ω, (|partialSum (fun k ↦ X (k + 1)) n ω| + |X (n + 1) ω|) ∂P := by
                exact integral_mono_ae (integrable_partialSum_shift P X hX_ident hX1_int (n + 1)).abs
                  hupper_int hpoint
        _ = (∫ ω, |partialSum (fun k ↦ X (k + 1)) n ω| ∂P) + ∫ ω, |X (n + 1) ω| ∂P := by
              rw [integral_add hSn_int.abs hXn_int.abs]
        _ = (∫ ω, |partialSum (fun k ↦ X (k + 1)) n ω| ∂P) + ∫ ω, |X 1 ω| ∂P := by
              rw [h_abs_eq]
        _ ≤ (n : ℝ) * ∫ ω, |X 1 ω| ∂P + ∫ ω, |X 1 ω| ∂P := by
              gcongr
        _ = ((n + 1 : ℕ) : ℝ) * ∫ ω, |X 1 ω| ∂P := by
              rw [Nat.cast_add, Nat.cast_one]
              ring

/-- The one-based partial sum of length `n` is independent of the indicator of `{T = n}` when the
count `T` is independent of the entire increment sequence. -/
theorem indepFun_partialSum_shift_natIndicator (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → ℕ)
    (X : ℕ → Ω → ℝ) (hTX_indep : T ⟂ᵢ[P] (fun ω ↦ fun n ↦ X (n + 1) ω)) (n : ℕ) :
    (fun ω ↦ partialSum (fun k ↦ X (k + 1)) n ω) ⟂ᵢ[P]
      (fun ω ↦ if T ω = n then (1 : ℝ) else 0) := by
  let seq : Ω → ℕ → ℝ := fun ω k ↦ X (k + 1) ω
  let ψ : (ℕ → ℝ) → ℝ := fun x ↦ ∑ i ∈ Finset.range n, x i
  let χ : ℕ → ℝ := fun k ↦ if k = n then 1 else 0
  have hψ_meas : Measurable ψ := by
    -- The partial-sum functional depends on finitely many measurable coordinates.
    refine Finset.measurable_sum (Finset.range n) ?_
    intro i hi
    exact measurable_pi_apply i
  have hχ_meas : Measurable χ := Measurable.of_discrete
  have hseq_eq : (fun ω ↦ ψ (seq ω)) = fun ω ↦ partialSum (fun k ↦ X (k + 1)) n ω := by
    -- The sequence functional is exactly the shifted partial sum.
    funext ω
    simp [seq, ψ, partialSum]
  have hatom_eq : (fun ω ↦ χ (T ω)) = (fun ω ↦ if T ω = n then (1 : ℝ) else 0) := by
    funext ω
    simp [χ]
  -- Compose the independence of `T` from the whole sequence with the finite partial-sum and atom
  -- functionals.
  have hmain : (fun ω ↦ ψ (seq ω)) ⟂ᵢ[P] fun ω ↦ χ (T ω) := by
    exact hTX_indep.symm.comp hψ_meas hχ_meas
  simpa [hseq_eq, hatom_eq] using hmain

/-- The sum weighted by the indicators of `t = n` over `n ≤ N` equals `a t` when `t ≤ N`,
and is zero otherwise. -/
theorem sum_range_mul_natIndicator_eq (a : ℕ → ℝ) (N t : ℕ) :
    ∑ n ∈ Finset.range (N + 1), a n * (if t = n then (1 : ℝ) else 0) =
      if t ≤ N then a t else 0 := by
  -- Rewrite the atom factor into a Kronecker-delta sum and evaluate the unique surviving term.
  calc
    ∑ n ∈ Finset.range (N + 1), a n * (if t = n then (1 : ℝ) else 0)
        = ∑ n ∈ Finset.range (N + 1), if t = n then a n else 0 := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            by_cases h : t = n
            · simp [h]
            · simp [h]
    _ = if t ∈ Finset.range (N + 1) then a t else 0 := by
          exact Finset.sum_ite_eq (Finset.range (N + 1)) t a
    _ = if t ≤ N then a t else 0 := by
          simp [Finset.mem_range]

/-- The indicator of `{T = n}` is almost everywhere strongly measurable when the real cast of
the natural-valued count `T` is integrable. -/
theorem aestronglyMeasurable_natIndicator (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → ℕ)
    (hT_int : Integrable (fun ω ↦ (T ω : ℝ)) P) (n : ℕ) :
    AEStronglyMeasurable (fun ω ↦ if T ω = n then (1 : ℝ) else 0) P := by
  let χ : ℝ → ℝ := fun x ↦ if x = n then 1 else 0
  have hχ_meas : Measurable χ := by
    -- The atom indicator is measurable as an `if` over a singleton fiber in `ℝ`.
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (isClosed_eq continuous_id continuous_const).measurableSet
  have hχ_eq : (fun ω ↦ if T ω = n then (1 : ℝ) else 0) = χ ∘ fun ω ↦ (T ω : ℝ) := by
    funext ω
    simp [χ]
  rw [hχ_eq]
  exact (hχ_meas.comp_aemeasurable hT_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable

/-- The indicator of `{T = n}` is integrable under a probability measure when the real cast of
the natural-valued count `T` is integrable. -/
theorem integrable_natIndicator (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → ℕ)
    (hT_int : Integrable (fun ω ↦ (T ω : ℝ)) P) (n : ℕ) :
    Integrable (fun ω ↦ if T ω = n then (1 : ℝ) else 0) P := by
  -- Compare the atom indicator with the integrable constant bound `1`.
  refine Integrable.mono' (integrable_const 1) (aestronglyMeasurable_natIndicator P T hT_int n) ?_
  filter_upwards with ω
  by_cases h : T ω = n
  · simp [h]
  · simp [h]

/-- For a count independent of the entire sequence of identically distributed increments, the
expectation of the stopped sum restricted to counts at most `N` equals the common increment
expectation times the expectation of the count restricted to the same range. The real cast of
the count and the first increment are integrable. -/
theorem integral_stoppedSum_truncation (P : Measure Ω)
    [IsProbabilityMeasure P] (T : Ω → ℕ) (X : ℕ → Ω → ℝ)
    (hTX_indep : T ⟂ᵢ[P] (fun ω ↦ fun n ↦ X (n + 1) ω))
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P)
    (hT_int : Integrable (fun ω ↦ (T ω : ℝ)) P) (hX1_int : Integrable (X 1) P) (N : ℕ) :
    ∫ ω, ∑ n ∈ Finset.range (N + 1),
        partialSum (fun k ↦ X (k + 1)) n ω * (if T ω = n then (1 : ℝ) else 0) ∂P =
      (∫ ω, X 1 ω ∂P) *
        ∫ ω, ∑ n ∈ Finset.range (N + 1), (n : ℝ) * (if T ω = n then (1 : ℝ) else 0) ∂P := by
  have hterm_int :
      ∀ n ∈ Finset.range (N + 1),
        Integrable
          (fun ω ↦ partialSum (fun k ↦ X (k + 1)) n ω * (if T ω = n then (1 : ℝ) else 0)) P := by
    intro n hn
    -- Each finite partial sum is integrable, and so is the bounded time atom.
    exact ProbabilityTheory.IndepFun.integrable_mul
      (indepFun_partialSum_shift_natIndicator P T X hTX_indep n)
      (integrable_partialSum_shift P X hX_ident hX1_int n)
      (integrable_natIndicator P T hT_int n)
  have htime_term_int :
      ∀ n ∈ Finset.range (N + 1),
        Integrable (fun ω ↦ (n : ℝ) * (if T ω = n then (1 : ℝ) else 0)) P := by
    intro n hn
    exact (integrable_natIndicator P T hT_int n).const_mul (n : ℝ)
  -- Expand the finite truncation, factor each fiber by independence, and regroup the common
  -- expectation `𝔼[X₁]`.
  rw [integral_finsetSum _ hterm_int]
  calc
    ∑ n ∈ Finset.range (N + 1),
        ∫ ω, partialSum (fun k ↦ X (k + 1)) n ω * (if T ω = n then (1 : ℝ) else 0) ∂P
        = ∑ n ∈ Finset.range (N + 1),
            ((∫ ω, partialSum (fun k ↦ X (k + 1)) n ω ∂P) *
              ∫ ω, (if T ω = n then (1 : ℝ) else 0) ∂P) := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            simpa using ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral
              (indepFun_partialSum_shift_natIndicator P T X hTX_indep n)
              (integrable_partialSum_shift P X hX_ident hX1_int n).aestronglyMeasurable
              (aestronglyMeasurable_natIndicator P T hT_int n)
    _ = ∑ n ∈ Finset.range (N + 1),
          (((n : ℝ) * ∫ ω, X 1 ω ∂P) *
            ∫ ω, (if T ω = n then (1 : ℝ) else 0) ∂P) := by
          refine Finset.sum_congr rfl ?_
          intro n hn
          rw [integral_partialSum_shift P X hX_ident hX1_int n]
    _ = (∫ ω, X 1 ω ∂P) *
          ∑ n ∈ Finset.range (N + 1),
            ∫ ω, (n : ℝ) * (if T ω = n then (1 : ℝ) else 0) ∂P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro n hn
          rw [MeasureTheory.integral_const_mul]
          ring
    _ = (∫ ω, X 1 ω ∂P) *
          ∫ ω, ∑ n ∈ Finset.range (N + 1),
            (n : ℝ) * (if T ω = n then (1 : ℝ) else 0) ∂P := by
          rw [integral_finsetSum _ htime_term_int]

/-- For a count independent of the entire sequence of identically distributed increments, the
expected absolute stopped sum restricted to counts at most `N` is bounded by the common absolute
increment expectation times the expectation of the count restricted to the same range. The real
cast of the count and the first increment are integrable. -/
theorem integral_abs_stoppedSum_truncation_le
    (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → ℕ) (X : ℕ → Ω → ℝ)
    (hTX_indep : T ⟂ᵢ[P] (fun ω ↦ fun n ↦ X (n + 1) ω))
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P)
    (hT_int : Integrable (fun ω ↦ (T ω : ℝ)) P) (hX1_int : Integrable (X 1) P) (N : ℕ) :
    ∫ ω, ∑ n ∈ Finset.range (N + 1),
        |partialSum (fun k ↦ X (k + 1)) n ω| * (if T ω = n then (1 : ℝ) else 0) ∂P ≤
      (∫ ω, |X 1 ω| ∂P) *
        ∫ ω, ∑ n ∈ Finset.range (N + 1), (n : ℝ) * (if T ω = n then (1 : ℝ) else 0) ∂P := by
  have hterm_int :
      ∀ n ∈ Finset.range (N + 1),
        Integrable
          (fun ω ↦ |partialSum (fun k ↦ X (k + 1)) n ω| * (if T ω = n then (1 : ℝ) else 0)) P := by
    intro n hn
    have habs_indep :
        (fun ω ↦ |partialSum (fun k ↦ X (k + 1)) n ω|) ⟂ᵢ[P]
          (fun ω ↦ if T ω = n then (1 : ℝ) else 0) := by
      exact
        (indepFun_partialSum_shift_natIndicator P T X hTX_indep n).comp continuous_abs.measurable measurable_id
    exact ProbabilityTheory.IndepFun.integrable_mul habs_indep
      (integrable_partialSum_shift P X hX_ident hX1_int n).abs
      (integrable_natIndicator P T hT_int n)
  have htime_term_int :
      ∀ n ∈ Finset.range (N + 1),
        Integrable (fun ω ↦ (n : ℝ) * (if T ω = n then (1 : ℝ) else 0)) P := by
    intro n hn
    exact (integrable_natIndicator P T hT_int n).const_mul (n : ℝ)
  -- Factor the absolute-value truncation on each fiber and insert the deterministic absolute
  -- expectation bound for the partial sums.
  rw [integral_finsetSum _ hterm_int]
  calc
    ∑ n ∈ Finset.range (N + 1),
        ∫ ω, |partialSum (fun k ↦ X (k + 1)) n ω| * (if T ω = n then (1 : ℝ) else 0) ∂P
        = ∑ n ∈ Finset.range (N + 1),
            ((∫ ω, |partialSum (fun k ↦ X (k + 1)) n ω| ∂P) *
              ∫ ω, (if T ω = n then (1 : ℝ) else 0) ∂P) := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            have habs_indep :
                (fun ω ↦ |partialSum (fun k ↦ X (k + 1)) n ω|) ⟂ᵢ[P]
                  (fun ω ↦ if T ω = n then (1 : ℝ) else 0) := by
              exact
                (indepFun_partialSum_shift_natIndicator P T X hTX_indep n).comp
                  continuous_abs.measurable measurable_id
            simpa using ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral habs_indep
              (integrable_partialSum_shift P X hX_ident hX1_int n).abs.aestronglyMeasurable
              (aestronglyMeasurable_natIndicator P T hT_int n)
    _ ≤ ∑ n ∈ Finset.range (N + 1),
          (((n : ℝ) * ∫ ω, |X 1 ω| ∂P) *
            ∫ ω, (if T ω = n then (1 : ℝ) else 0) ∂P) := by
          refine Finset.sum_le_sum ?_
          intro n hn
          have hatom_nonneg :
              0 ≤ ∫ ω, (if T ω = n then (1 : ℝ) else 0) ∂P := by
            exact integral_nonneg fun ω ↦ by
              by_cases h : T ω = n
              · simp [h]
              · simp [h]
          exact mul_le_mul_of_nonneg_right
            (integral_abs_partialSum_shift_le P X hX_ident hX1_int n)
            hatom_nonneg
    _ = (∫ ω, |X 1 ω| ∂P) *
          ∑ n ∈ Finset.range (N + 1),
            ∫ ω, (n : ℝ) * (if T ω = n then (1 : ℝ) else 0) ∂P := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro n hn
          rw [MeasureTheory.integral_const_mul]
          ring
    _ = (∫ ω, |X 1 ω| ∂P) *
          ∫ ω, ∑ n ∈ Finset.range (N + 1),
            (n : ℝ) * (if T ω = n then (1 : ℝ) else 0) ∂P := by
          rw [integral_finsetSum _ htime_term_int]

-- First establish integrability of the stopped sum using the fibers `{ω | T ω = n}`,
-- the integrability of `T`, and the common integrability of the identically distributed
-- increments. Then compute the integrals of the finite fiber sums and pass to the limit.
/-- Wald's identity for a natural-valued count `T` independent of the entire sequence of
identically distributed real increments `X₁, X₂, …`. If the real cast of `T` and `X₁` are
integrable, the one-based partial sum stopped at `T` is integrable and its expectation is the
product of the expectations of `T` and `X₁`. -/
theorem wald_identity (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → ℕ)
    (X : ℕ → Ω → ℝ) (hTX_indep : T ⟂ᵢ[P] (fun ω ↦ fun n ↦ X (n + 1) ω))
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P)
    (hT_int : Integrable (fun ω ↦ (T ω : ℝ)) P) (hX1_int : Integrable (X 1) P) :
    Integrable (stoppedValue (partialSum (fun k ↦ X (k + 1))) (fun ω ↦ (T ω : WithTop ℕ))) P ∧
      ∫ ω, stoppedValue (partialSum (fun k ↦ X (k + 1))) (fun ω ↦ (T ω : WithTop ℕ)) ω ∂P =
        (∫ ω, (T ω : ℝ) ∂P) * ∫ ω, X 1 ω ∂P := by
  let Y : Ω → ℝ := stoppedValue (partialSum (fun k ↦ X (k + 1))) (fun ω ↦ (T ω : WithTop ℕ))
  let F : ℕ → Ω → ℝ := fun N ω ↦
    ∑ n ∈ Finset.range (N + 1),
      partialSum (fun k ↦ X (k + 1)) n ω * (if T ω = n then (1 : ℝ) else 0)
  let G : ℕ → Ω → ℝ := fun N ω ↦
    ∑ n ∈ Finset.range (N + 1),
      |partialSum (fun k ↦ X (k + 1)) n ω| * (if T ω = n then (1 : ℝ) else 0)
  let W : ℕ → Ω → ℝ := fun N ω ↦
    ∑ n ∈ Finset.range (N + 1), (n : ℝ) * (if T ω = n then (1 : ℝ) else 0)
  have hY_eq : Y = fun ω ↦ partialSum (fun k ↦ X (k + 1)) (T ω) ω := by
    funext ω
    change partialSum (fun k ↦ X (k + 1)) ((T ω : WithTop ℕ)).untopA ω =
      partialSum (fun k ↦ X (k + 1)) (T ω) ω
    rfl
  have hF_int : ∀ N, Integrable (F N) P := by
    intro N
    -- Each signed truncation is a finite sum of integrable fiber contributions.
    exact integrable_finsetSum _ fun n hn ↦
      ProbabilityTheory.IndepFun.integrable_mul
        (indepFun_partialSum_shift_natIndicator P T X hTX_indep n)
        (integrable_partialSum_shift P X hX_ident hX1_int n)
        (integrable_natIndicator P T hT_int n)
  have hG_int : ∀ N, Integrable (G N) P := by
    intro N
    -- Each absolute truncation is a finite sum of integrable nonnegative fiber contributions.
    exact integrable_finsetSum _ fun n hn ↦ by
      have habs_indep :
          (fun ω ↦ |partialSum (fun k ↦ X (k + 1)) n ω|) ⟂ᵢ[P]
            (fun ω ↦ if T ω = n then (1 : ℝ) else 0) := by
        exact
          (indepFun_partialSum_shift_natIndicator P T X hTX_indep n).comp
            continuous_abs.measurable measurable_id
      exact ProbabilityTheory.IndepFun.integrable_mul habs_indep
        (integrable_partialSum_shift P X hX_ident hX1_int n).abs
        (integrable_natIndicator P T hT_int n)
  have hF_eq :
      ∀ N ω, F N ω = if T ω ≤ N then Y ω else 0 := by
    intro N ω
    -- Collapse the finite atom sum to the unique active fiber `{T = T ω}`.
    rw [hY_eq]
    exact
      (sum_range_mul_natIndicator_eq
        (fun n ↦ partialSum (fun k ↦ X (k + 1)) n ω) N (T ω))
  have hG_eq :
      ∀ N ω, G N ω = if T ω ≤ N then |Y ω| else 0 := by
    intro N ω
    -- The absolute truncation is the cutoff version of `|S_T|`.
    rw [hY_eq]
    exact
      (sum_range_mul_natIndicator_eq
        (fun n ↦ |partialSum (fun k ↦ X (k + 1)) n ω|) N (T ω))
  have hW_eq :
      ∀ N ω, W N ω = if T ω ≤ N then (T ω : ℝ) else 0 := by
    intro N ω
    -- The time truncation is the cutoff version of the counting variable itself.
    exact sum_range_mul_natIndicator_eq (fun n ↦ (n : ℝ)) N (T ω)
  have hW_int : ∀ N, Integrable (W N) P := by
    intro N
    have hχ_meas : Measurable (fun x : ℝ ↦ if x ≤ N then x else 0) := by
      -- The truncation map on `ℝ` is measurable.
      refine Measurable.ite ?_ measurable_id measurable_const
      exact (isClosed_le continuous_id continuous_const).measurableSet
    have hW_aesm : AEStronglyMeasurable (W N) P := by
      have hcomp :
          AEStronglyMeasurable ((fun x : ℝ ↦ if x ≤ N then x else 0) ∘ fun ω ↦ (T ω : ℝ)) P :=
        (hχ_meas.comp_aemeasurable hT_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      have hcomp_eq :
          ((fun x : ℝ ↦ if x ≤ N then x else 0) ∘ fun ω ↦ (T ω : ℝ)) = W N := by
        funext ω
        simp [hW_eq N ω]
      simpa [hcomp_eq] using hcomp
    -- The cutoff time variable is dominated by the original integrable time variable.
    refine Integrable.mono' hT_int hW_aesm ?_
    filter_upwards with ω
    by_cases h : T ω ≤ N
    · simp [hW_eq N ω, h]
    · simp [hW_eq N ω, h, Nat.cast_nonneg]
  have hF_tendsto :
      ∀ᵐ ω ∂P, Filter.Tendsto (fun N ↦ F N ω) Filter.atTop (nhds (Y ω)) := by
    -- Route correction: after rewriting the truncations as cutoff functions, the limit is
    -- eventually constant instead of a raw limit of fiber sums.
    filter_upwards with ω
    have hEq : (fun _ : ℕ ↦ Y ω) =ᶠ[Filter.atTop] fun N ↦ F N ω := by
      refine Filter.eventually_atTop.2 ?_
      refine ⟨T ω, ?_⟩
      intro N hN
      simp [hF_eq, hN]
    exact Filter.Tendsto.congr' hEq tendsto_const_nhds
  have hY_aesm : AEStronglyMeasurable Y P :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop (fun N ↦ (hF_int N).aestronglyMeasurable)
      hF_tendsto
  have hW_nonneg : ∀ N, 0 ≤ᶠ[ae P] W N := by
    intro N
    filter_upwards with ω
    by_cases h : T ω ≤ N
    · simp [hW_eq N ω, h, Nat.cast_nonneg]
    · simp [hW_eq N ω, h]
  have hW_le_time : ∀ N, ∀ᵐ ω ∂P, W N ω ≤ (T ω : ℝ) := by
    intro N
    filter_upwards with ω
    by_cases h : T ω ≤ N
    · simp [hW_eq N ω, h]
    · simp [hW_eq N ω, h, Nat.cast_nonneg]
  have hW_integral_le_time : ∀ N, ∫ ω, W N ω ∂P ≤ ∫ ω, (T ω : ℝ) ∂P := by
    intro N
    exact integral_mono_ae (hW_int N) hT_int (hW_le_time N)
  have habsX1_nonneg : 0 ≤ ∫ ω, |X 1 ω| ∂P := by
    exact integral_nonneg fun ω ↦ abs_nonneg _
  let C : ℝ := (∫ ω, |X 1 ω| ∂P) * ∫ ω, (T ω : ℝ) ∂P
  have hG_integral_bound : ∀ N, ∫ ω, G N ω ∂P ≤ C := by
    intro N
    -- Combine the truncation-level bound with the integrable domination of the truncated time.
    calc
      ∫ ω, G N ω ∂P
          ≤ (∫ ω, |X 1 ω| ∂P) * ∫ ω, W N ω ∂P := by
              simpa [G, W] using
                integral_abs_stoppedSum_truncation_le
                  P T X hTX_indep hX_ident hT_int hX1_int N
      _ ≤ (∫ ω, |X 1 ω| ∂P) * ∫ ω, (T ω : ℝ) ∂P := by
            exact mul_le_mul_of_nonneg_left (hW_integral_le_time N) habsX1_nonneg
  have hG_nonneg : ∀ N, 0 ≤ᶠ[ae P] G N := by
    intro N
    filter_upwards with ω
    by_cases h : T ω ≤ N
    · simp [hG_eq N ω, h, abs_nonneg]
    · simp [hG_eq N ω, h]
  have hG_lintegral_tendsto :
      Filter.Tendsto
        (fun N ↦ ∫⁻ ω, ENNReal.ofReal (G N ω) ∂P) Filter.atTop
        (nhds (∫⁻ ω, ENNReal.ofReal |Y ω| ∂P)) := by
    -- The absolute truncations increase pointwise to `|S_T|`.
    refine MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
    · intro N
      simpa using (hG_int N).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    · filter_upwards with ω
      intro m n hmn
      by_cases hm : T ω ≤ m
      · have hn : T ω ≤ n := le_trans hm hmn
        simp [hG_eq, hm, hn]
      · by_cases hn : T ω ≤ n
        · simp [hG_eq, hm, hn]
        · simp [hG_eq, hm, hn]
    · filter_upwards with ω
      have hEq :
          (fun _ : ℕ ↦ ENNReal.ofReal |Y ω|) =ᶠ[Filter.atTop]
            fun N ↦ ENNReal.ofReal (G N ω) := by
        refine Filter.eventually_atTop.2 ?_
        refine ⟨T ω, ?_⟩
        intro N hN
        simp [hG_eq, hN]
      exact Filter.Tendsto.congr' hEq tendsto_const_nhds
  have hG_lintegral_bound :
      ∫⁻ ω, ENNReal.ofReal |Y ω| ∂P ≤ ENNReal.ofReal C := by
    refine le_of_tendsto' hG_lintegral_tendsto ?_
    intro N
    calc
      ∫⁻ ω, ENNReal.ofReal (G N ω) ∂P = ENNReal.ofReal (∫ ω, G N ω ∂P) := by
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hG_int N) (hG_nonneg N)]
      _ ≤ ENNReal.ofReal C := by
        exact ENNReal.ofReal_le_ofReal (hG_integral_bound N)
  have habsY_hfi : HasFiniteIntegral (fun ω ↦ |Y ω|) P := by
    refine (MeasureTheory.hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun ω ↦ abs_nonneg _)).2 ?_
    exact lt_of_le_of_lt hG_lintegral_bound ENNReal.ofReal_lt_top
  have hY_hfi : HasFiniteIntegral Y P := by
    have hnorm_hfi : HasFiniteIntegral (fun ω ↦ ‖Y ω‖) P := by
      simpa [Real.norm_eq_abs] using habsY_hfi
    exact (MeasureTheory.hasFiniteIntegral_norm_iff Y).1 hnorm_hfi
  have hY_int : Integrable Y P := ⟨hY_aesm, hY_hfi⟩
  have hF_bound : ∀ N, ∀ᵐ ω ∂P, ‖F N ω‖ ≤ |Y ω| := by
    intro N
    filter_upwards with ω
    by_cases h : T ω ≤ N
    · simp [hF_eq N ω, h, Real.norm_eq_abs]
    · simp [hF_eq N ω, h]
  have hF_integral_tendsto :
      Filter.Tendsto (fun N ↦ ∫ ω, F N ω ∂P) Filter.atTop (nhds (∫ ω, Y ω ∂P)) := by
    -- With `S_T` now known integrable, the signed truncations converge by dominated convergence.
    exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun ω ↦ |Y ω|)
      (fun N ↦ (hF_int N).aestronglyMeasurable) hY_int.abs hF_bound hF_tendsto
  have hW_tendsto :
      ∀ᵐ ω ∂P, Filter.Tendsto (fun N ↦ W N ω) Filter.atTop (nhds ((T ω : ℝ))) := by
    filter_upwards with ω
    have hEq : (fun _ : ℕ ↦ (T ω : ℝ)) =ᶠ[Filter.atTop] fun N ↦ W N ω := by
      refine Filter.eventually_atTop.2 ?_
      refine ⟨T ω, ?_⟩
      intro N hN
      simp [hW_eq, hN]
    exact Filter.Tendsto.congr' hEq tendsto_const_nhds
  have hW_bound : ∀ N, ∀ᵐ ω ∂P, ‖W N ω‖ ≤ (T ω : ℝ) := by
    intro N
    filter_upwards with ω
    by_cases h : T ω ≤ N
    · simp [hW_eq N ω, h]
    · simp [hW_eq N ω, h, Nat.cast_nonneg]
  have hW_integral_tendsto :
      Filter.Tendsto (fun N ↦ ∫ ω, W N ω ∂P) Filter.atTop
        (nhds (∫ ω, (T ω : ℝ) ∂P)) := by
    exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun ω ↦ (T ω : ℝ))
      (fun N ↦ (hW_int N).aestronglyMeasurable) hT_int hW_bound hW_tendsto
  have htrunc_eq :
      (fun N ↦ ∫ ω, F N ω ∂P) =ᶠ[Filter.atTop]
        fun N ↦ (∫ ω, X 1 ω ∂P) * ∫ ω, W N ω ∂P := by
    exact Filter.Eventually.of_forall fun N ↦ by
      simpa [F, W] using
        integral_stoppedSum_truncation
          P T X hTX_indep hX_ident hT_int hX1_int N
  have hright_tendsto :
      Filter.Tendsto (fun N ↦ (∫ ω, X 1 ω ∂P) * ∫ ω, W N ω ∂P) Filter.atTop
        (nhds ((∫ ω, X 1 ω ∂P) * ∫ ω, (T ω : ℝ) ∂P)) := by
    exact Filter.Tendsto.const_mul (∫ ω, X 1 ω ∂P) hW_integral_tendsto
  have h_expectation :
      ∫ ω, Y ω ∂P = (∫ ω, X 1 ω ∂P) * ∫ ω, (T ω : ℝ) ∂P := by
    exact tendsto_nhds_unique (Filter.Tendsto.congr' htrunc_eq hF_integral_tendsto) hright_tendsto
  exact ⟨by simpa [Y] using hY_int, by simpa [Y, mul_comm] using h_expectation⟩

/-- If the real cast of a natural-valued count is square-integrable, the count is almost
everywhere measurable. -/
private lemma aemeasurable_nat_of_memLp_cast (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → ℕ)
    (hT_memLp : MemLp (fun ω ↦ (T ω : ℝ)) 2 P) :
    AEMeasurable T P := by
  exact (MeasurableEmbedding.natCast (α := ℝ)).aemeasurable_comp_iff.mp
    hT_memLp.aemeasurable

/-- Each one-based partial sum of identically distributed increments is square-integrable
when the first increment is square-integrable. -/
theorem memLp_partialSum_shift_two (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P) (hX1_memLp : MemLp (X 1) 2 P) :
    ∀ n, MemLp (partialSum (fun k ↦ X (k + 1)) n) 2 P := by
  intro n
  induction n with
  | zero =>
      rw [show partialSum (fun k ↦ X (k + 1)) 0 = (fun _ : Ω ↦ (0 : ℝ)) by
        funext ω
        simp [partialSum]]
      exact memLp_const (0 : ℝ)
  | succ n ih =>
      have hXn_memLp : MemLp (X (n + 1)) 2 P := (hX_ident n).memLp_iff.mpr hX1_memLp
      -- Add the next `L²` increment using the one-based recursion.
      rw [show partialSum (fun k ↦ X (k + 1)) (n + 1) =
          (fun ω ↦ partialSum (fun k ↦ X (k + 1)) n ω + X (n + 1) ω) from by
            funext ω
            exact partialSum_shift_succ X n ω]
      exact ih.add hXn_memLp

/-- Independence of the shifted sequence gives pairwise independence of the increments
with indices in the interval from `1` through `n`. -/
private lemma pairwise_indepFun_Icc_of_shift (P : Measure Ω) [IsProbabilityMeasure P] (X : ℕ → Ω → ℝ)
    (hX_indep : iIndepFun (fun n ↦ X (n + 1)) P) (n : ℕ) :
    Set.Pairwise (↑(Finset.Icc 1 n) : Set ℕ) (fun i j ↦ X i ⟂ᵢ[P] X j) := by
  intro i hi j hj hij
  have hi_add : i - 1 + 1 = i := Nat.sub_add_cancel (Finset.mem_Icc.mp hi).1
  have hj_add : j - 1 + 1 = j := Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1
  have hij' : i - 1 ≠ j - 1 := by
    intro h
    exact hij (hi_add.symm.trans ((congrArg (· + 1) h).trans hj_add))
  -- Shift the indices to the zero-based convention used by `iIndepFun`.
  simpa only [hi_add, hj_add] using hX_indep.indepFun hij'

/-- The variance of the one-based partial sum of length `n` is `n * Var[X 1; P]` for
independent, identically distributed, square-integrable increments. -/
theorem variance_partialSum_shift (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX_indep : iIndepFun (fun n ↦ X (n + 1)) P)
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P) (hX1_memLp : MemLp (X 1) 2 P) :
    ∀ n, Var[partialSum (fun k ↦ X (k + 1)) n; P] = (n : ℝ) * Var[X 1; P] := by
  intro n
  -- Rewrite the partial sum as a finite sum and apply variance additivity for pairwise
  -- independent `L²` summands.
  rw [show partialSum (fun k ↦ X (k + 1)) n = (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, X i ω) by
    funext ω
    exact partialSum_textbook_apply X n ω]
  have hsum :
      Var[(∑ i ∈ Finset.Icc 1 n, X i); P] = (n : ℝ) * Var[X 1; P] :=
    (IndepFun.variance_sum
      (fun i hi ↦ by
        have hi_pos : 0 < i := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hi).1
        have hi_sub_add : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.succ_le_of_lt hi_pos)
        have h_mem : MemLp (X ((i - 1) + 1)) 2 P := (hX_ident (i - 1)).memLp_iff.mpr hX1_memLp
        simpa [hi_sub_add] using h_mem)
      (pairwise_indepFun_Icc_of_shift P X hX_indep n)).trans <|
      by
        calc
          ∑ i ∈ Finset.Icc 1 n, Var[X i; P]
              = ∑ i ∈ Finset.Icc 1 n, Var[X 1; P] := by
                  refine Finset.sum_congr rfl ?_
                  intro i hi
                  have hi_pos : 0 < i := lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hi).1
                  have hi_sub_add : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.succ_le_of_lt hi_pos)
                  have h_var : Var[X ((i - 1) + 1); P] = Var[X 1; P] :=
                    (hX_ident (i - 1)).variance_eq
                  simpa [hi_sub_add] using h_var
          _ = ((Finset.Icc 1 n).card : ℝ) * Var[X 1; P] := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ = (n : ℝ) * Var[X 1; P] := by
                simp
  rw [show (∑ i ∈ Finset.Icc 1 n, X i) = (fun ω ↦ ∑ i ∈ Finset.Icc 1 n, X i ω) by
        funext ω
        simp] at hsum
  exact hsum

/-- For independent, identically distributed, square-integrable increments, the raw second moment
of the one-based partial sum of length `n` is `n * Var[X 1; P] + n ^ 2 * (P[X 1]) ^ 2`. -/
theorem integral_sq_partialSum_shift (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hX_indep : iIndepFun (fun n ↦ X (n + 1)) P)
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P) (hX1_memLp : MemLp (X 1) 2 P) :
    ∀ n : ℕ,
      P[fun ω ↦ (partialSum (fun k ↦ X (k + 1)) n ω) ^ 2] =
        (n : ℝ) * Var[X 1; P] + (n : ℝ) ^ 2 * (P[X 1]) ^ 2 := by
  intro n
  have hSn_memLp := memLp_partialSum_shift_two P X hX_ident hX1_memLp n
  -- Split the second moment into variance plus squared mean, then identify each part.
  calc
    P[fun ω ↦ (partialSum (fun k ↦ X (k + 1)) n ω) ^ 2]
        = Var[partialSum (fun k ↦ X (k + 1)) n; P] +
            P[partialSum (fun k ↦ X (k + 1)) n] ^ 2 := by
            have hvar :=
              congrArg (fun r : ℝ ↦ r + P[partialSum (fun k ↦ X (k + 1)) n] ^ 2)
                (variance_eq_sub hSn_memLp)
            ring_nf at hvar
            simpa [Pi.pow_apply, Nat.add_comm] using hvar.symm
    _ = (n : ℝ) * Var[X 1; P] + ((n : ℝ) * P[X 1]) ^ 2 := by
          rw [variance_partialSum_shift P X hX_indep hX_ident hX1_memLp n,
            integral_partialSum_shift P X hX_ident
              (hX1_memLp.integrable one_le_two) n]
    _ = (n : ℝ) * Var[X 1; P] + (n : ℝ) ^ 2 * (P[X 1]) ^ 2 := by
          ring

/-- If the count is independent of the entire increment sequence, the squared one-based partial
sum of length `n` is independent of the indicator of `{T = n}`. -/
private lemma indepFun_sq_partialSum_shift_natIndicator (P : Measure Ω) [IsProbabilityMeasure P] (T : Ω → ℕ)
    (X : ℕ → Ω → ℝ) (hTX_indep : T ⟂ᵢ[P] (fun ω ↦ fun n ↦ X (n + 1) ω)) (n : ℕ) :
    (fun ω ↦ (partialSum (fun k ↦ X (k + 1)) n ω) ^ 2) ⟂ᵢ[P]
      (fun ω ↦ if T ω = n then (1 : ℝ) else 0) := by
  -- Compose the time-atom independence with the measurable squaring map.
  exact (indepFun_partialSum_shift_natIndicator P T X hTX_indep n).comp
    (measurable_id.pow_const (2 : ℕ)) measurable_id

/-- For a count independent of the entire sequence of independent, identically distributed increments,
the expected stopped square on `{T ≤ N}` is the truncated first count moment times the increment
variance plus the truncated second count moment times the squared increment mean. The real cast
of the count and the first increment are square-integrable. -/
private lemma integral_sq_stoppedSum_truncation (P : Measure Ω)
    [IsProbabilityMeasure P] (T : Ω → ℕ) (X : ℕ → Ω → ℝ)
    (hTX_indep : T ⟂ᵢ[P] (fun ω ↦ fun n ↦ X (n + 1) ω))
    (hX_indep : iIndepFun (fun n ↦ X (n + 1)) P)
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P)
    (hT_memLp : MemLp (fun ω ↦ (T ω : ℝ)) 2 P) (hX1_memLp : MemLp (X 1) 2 P) (N : ℕ) :
    ∫ ω, ∑ n ∈ Finset.range (N + 1),
        (partialSum (fun k ↦ X (k + 1)) n ω) ^ 2 * (if T ω = n then (1 : ℝ) else 0) ∂P =
      Var[X 1; P] *
          ∫ ω, ∑ n ∈ Finset.range (N + 1), (n : ℝ) * (if T ω = n then (1 : ℝ) else 0) ∂P +
        (P[X 1]) ^ 2 *
          ∫ ω, ∑ n ∈ Finset.range (N + 1), (n : ℝ) ^ 2 * (if T ω = n then (1 : ℝ) else 0) ∂P := by
  have hT_int : Integrable (fun ω ↦ (T ω : ℝ)) P := hT_memLp.integrable one_le_two
  have hterm_int :
      ∀ n ∈ Finset.range (N + 1),
        Integrable (fun ω ↦
          (partialSum (fun k ↦ X (k + 1)) n ω) ^ 2 * (if T ω = n then (1 : ℝ) else 0)) P := by
    intro n hn
    -- Each square term is integrable, and the time atom is bounded.
    exact ProbabilityTheory.IndepFun.integrable_mul
      (indepFun_sq_partialSum_shift_natIndicator P T X hTX_indep n)
      ((memLp_partialSum_shift_two P X hX_ident hX1_memLp n).integrable_sq)
      (integrable_natIndicator P T hT_int n)
  have hW1_term_int :
      ∀ n ∈ Finset.range (N + 1),
        Integrable (fun ω ↦ (n : ℝ) * (if T ω = n then (1 : ℝ) else 0)) P := by
    intro n hn
    exact (integrable_natIndicator P T hT_int n).const_mul (n : ℝ)
  have hW2_term_int :
      ∀ n ∈ Finset.range (N + 1),
        Integrable (fun ω ↦ (n : ℝ) ^ 2 * (if T ω = n then (1 : ℝ) else 0)) P := by
    intro n hn
    exact (integrable_natIndicator P T hT_int n).const_mul ((n : ℝ) ^ 2)
  -- Expand the finite square truncation, factor each atom by independence, and insert the closed
  -- formula for the deterministic second moment.
  rw [integral_finsetSum _ hterm_int]
  calc
    ∑ n ∈ Finset.range (N + 1),
        ∫ ω, (partialSum (fun k ↦ X (k + 1)) n ω) ^ 2 * (if T ω = n then (1 : ℝ) else 0) ∂P
        = ∑ n ∈ Finset.range (N + 1),
            ((∫ ω, (partialSum (fun k ↦ X (k + 1)) n ω) ^ 2 ∂P) *
              ∫ ω, (if T ω = n then (1 : ℝ) else 0) ∂P) := by
            refine Finset.sum_congr rfl ?_
            intro n hn
            have hsq_int : Integrable (fun ω ↦ (partialSum (fun k ↦ X (k + 1)) n ω) ^ 2) P :=
              (memLp_partialSum_shift_two P X hX_ident hX1_memLp n).integrable_sq
            simpa using ProbabilityTheory.IndepFun.integral_mul_eq_mul_integral
              (indepFun_sq_partialSum_shift_natIndicator P T X hTX_indep n)
              hsq_int.aestronglyMeasurable
              (aestronglyMeasurable_natIndicator P T hT_int n)
    _ = ∑ n ∈ Finset.range (N + 1),
          (((n : ℝ) * Var[X 1; P] + (n : ℝ) ^ 2 * (P[X 1]) ^ 2) *
            ∫ ω, (if T ω = n then (1 : ℝ) else 0) ∂P) := by
          refine Finset.sum_congr rfl ?_
          intro n hn
          rw [integral_sq_partialSum_shift P X hX_indep hX_ident hX1_memLp n]
    _ = ∑ n ∈ Finset.range (N + 1),
          (Var[X 1; P] * ∫ ω, (n : ℝ) * (if T ω = n then (1 : ℝ) else 0) ∂P +
            (P[X 1]) ^ 2 * ∫ ω, (n : ℝ) ^ 2 * (if T ω = n then (1 : ℝ) else 0) ∂P) := by
          refine Finset.sum_congr rfl ?_
          intro n hn
          rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
          ring
    _ = Var[X 1; P] *
          ∑ n ∈ Finset.range (N + 1),
            ∫ ω, (n : ℝ) * (if T ω = n then (1 : ℝ) else 0) ∂P +
        (P[X 1]) ^ 2 *
          ∑ n ∈ Finset.range (N + 1),
            ∫ ω, (n : ℝ) ^ 2 * (if T ω = n then (1 : ℝ) else 0) ∂P := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ = Var[X 1; P] *
          ∫ ω, ∑ n ∈ Finset.range (N + 1), (n : ℝ) * (if T ω = n then (1 : ℝ) else 0) ∂P +
        (P[X 1]) ^ 2 *
          ∫ ω, ∑ n ∈ Finset.range (N + 1), (n : ℝ) ^ 2 * (if T ω = n then (1 : ℝ) else 0) ∂P := by
          rw [integral_finsetSum _ hW1_term_int, integral_finsetSum _ hW2_term_int]

/-- For a count independent of the entire sequence of independent, identically distributed increments,
the stopped square is integrable if the real cast of the count and the first increment are
square-integrable. Its expectation is the mean count times the increment variance plus the
second count moment times the squared increment mean. -/
theorem integral_sq_stoppedSum (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → ℕ) (X : ℕ → Ω → ℝ)
    (hTX_indep : T ⟂ᵢ[P] (fun ω ↦ fun n ↦ X (n + 1) ω))
    (hX_indep : iIndepFun (fun n ↦ X (n + 1)) P)
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P)
    (hT_memLp : MemLp (fun ω ↦ (T ω : ℝ)) 2 P) (hX1_memLp : MemLp (X 1) 2 P) :
    Integrable
        (fun ω ↦
          (stoppedValue (partialSum (fun k ↦ X (k + 1))) (fun ω ↦ (T ω : WithTop ℕ)) ω) ^ 2) P ∧
      P[fun ω ↦
          (stoppedValue (partialSum (fun k ↦ X (k + 1))) (fun ω ↦ (T ω : WithTop ℕ)) ω) ^ 2] =
        P[fun ω ↦ (T ω : ℝ)] * Var[X 1; P] +
          P[fun ω ↦ ((T ω : ℝ) ^ 2)] * (P[X 1]) ^ 2 := by
  let Y : Ω → ℝ := stoppedValue (partialSum (fun k ↦ X (k + 1))) (fun ω ↦ (T ω : WithTop ℕ))
  let F2 : ℕ → Ω → ℝ := fun N ω ↦
    ∑ n ∈ Finset.range (N + 1),
      (partialSum (fun k ↦ X (k + 1)) n ω) ^ 2 * (if T ω = n then (1 : ℝ) else 0)
  let W1 : ℕ → Ω → ℝ := fun N ω ↦
    ∑ n ∈ Finset.range (N + 1), (n : ℝ) * (if T ω = n then (1 : ℝ) else 0)
  let W2 : ℕ → Ω → ℝ := fun N ω ↦
    ∑ n ∈ Finset.range (N + 1), (n : ℝ) ^ 2 * (if T ω = n then (1 : ℝ) else 0)
  have hT_int : Integrable (fun ω ↦ (T ω : ℝ)) P := hT_memLp.integrable one_le_two
  have hT_sq_int : Integrable (fun ω ↦ ((T ω : ℝ) ^ 2)) P := hT_memLp.integrable_sq
  have hX1_int : Integrable (X 1) P := hX1_memLp.integrable one_le_two
  have hY_eq : Y = fun ω ↦ partialSum (fun k ↦ X (k + 1)) (T ω) ω := by
    funext ω
    change partialSum (fun k ↦ X (k + 1)) ((T ω : WithTop ℕ)).untopA ω =
      partialSum (fun k ↦ X (k + 1)) (T ω) ω
    rfl
  have hY_int : Integrable Y P := by
    -- Reuse Wald's identity to get the basic measurability and `L¹` control of the stopped sum.
    simpa [Y] using (wald_identity P T X hTX_indep hX_ident hT_int hX1_int).1
  have hF2_int : ∀ N, Integrable (F2 N) P := by
    intro N
    -- Each square truncation is a finite sum of integrable atom contributions.
    exact integrable_finsetSum _ fun n hn ↦
      ProbabilityTheory.IndepFun.integrable_mul
        (indepFun_sq_partialSum_shift_natIndicator P T X hTX_indep n)
        ((memLp_partialSum_shift_two P X hX_ident hX1_memLp n).integrable_sq)
        (integrable_natIndicator P T hT_int n)
  have hF2_eq : ∀ N ω, F2 N ω = if T ω ≤ N then (Y ω) ^ 2 else 0 := by
    intro N ω
    -- Collapse the atom sum to the unique active time fiber and identify the stopped square.
    rw [hY_eq]
    exact sum_range_mul_natIndicator_eq
      (fun n ↦ (partialSum (fun k ↦ X (k + 1)) n ω) ^ 2) N (T ω)
  have hW1_eq : ∀ N ω, W1 N ω = if T ω ≤ N then (T ω : ℝ) else 0 := by
    intro N ω
    -- The first-moment truncation is the cutoff version of the time variable itself.
    exact sum_range_mul_natIndicator_eq (fun n ↦ (n : ℝ)) N (T ω)
  have hW2_eq : ∀ N ω, W2 N ω = if T ω ≤ N then ((T ω : ℝ) ^ 2) else 0 := by
    intro N ω
    -- The second-moment truncation is the cutoff version of the squared time variable.
    exact sum_range_mul_natIndicator_eq (fun n ↦ (n : ℝ) ^ 2) N (T ω)
  have hW1_int : ∀ N, Integrable (W1 N) P := by
    intro N
    have hχ_meas : Measurable (fun x : ℝ ↦ if x ≤ N then x else 0) := by
      refine Measurable.ite ?_ measurable_id measurable_const
      exact (isClosed_le continuous_id continuous_const).measurableSet
    have hW1_aesm : AEStronglyMeasurable (W1 N) P := by
      have hcomp :
          AEStronglyMeasurable ((fun x : ℝ ↦ if x ≤ N then x else 0) ∘ fun ω ↦ (T ω : ℝ)) P :=
        (hχ_meas.comp_aemeasurable hT_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      have hcomp_eq :
          ((fun x : ℝ ↦ if x ≤ N then x else 0) ∘ fun ω ↦ (T ω : ℝ)) = W1 N := by
        funext ω
        simp [hW1_eq N ω]
      simpa [hcomp_eq] using hcomp
    -- The cutoff time variable is dominated by the original integrable time variable.
    refine Integrable.mono' hT_int hW1_aesm ?_
    filter_upwards with ω
    by_cases h : T ω ≤ N
    · simp [hW1_eq N ω, h]
    · simp [hW1_eq N ω, h, Nat.cast_nonneg]
  have hW2_int : ∀ N, Integrable (W2 N) P := by
    intro N
    have hχ_meas : Measurable (fun x : ℝ ↦ if x ≤ N then x ^ 2 else 0) := by
      refine Measurable.ite ?_ (measurable_id.pow_const (2 : ℕ)) measurable_const
      exact (isClosed_le continuous_id continuous_const).measurableSet
    have hW2_aesm : AEStronglyMeasurable (W2 N) P := by
      have hcomp :
          AEStronglyMeasurable
            ((fun x : ℝ ↦ if x ≤ N then x ^ 2 else 0) ∘ fun ω ↦ (T ω : ℝ)) P :=
        (hχ_meas.comp_aemeasurable hT_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      have hcomp_eq :
          ((fun x : ℝ ↦ if x ≤ N then x ^ 2 else 0) ∘ fun ω ↦ (T ω : ℝ)) = W2 N := by
        funext ω
        simp [hW2_eq N ω]
      simpa [hcomp_eq] using hcomp
    -- The squared cutoff is dominated by the square of the integrable time variable.
    refine Integrable.mono' hT_sq_int hW2_aesm ?_
    filter_upwards with ω
    by_cases h : T ω ≤ N
    · simp [hW2_eq N ω, h]
    · simp [hW2_eq N ω, h]
  have hF2_nonneg : ∀ N, ∀ᵐ ω ∂P, 0 ≤ F2 N ω := by
    intro N
    filter_upwards with ω
    by_cases h : T ω ≤ N
    · simp [hF2_eq N ω, h, sq_nonneg]
    · simp [hF2_eq N ω, h]
  have hF2_lintegral_tendsto :
      Filter.Tendsto
        (fun N ↦ ∫⁻ ω, ENNReal.ofReal (F2 N ω) ∂P) Filter.atTop
        (nhds (∫⁻ ω, ENNReal.ofReal ((Y ω) ^ 2) ∂P)) := by
    -- The atom truncations make the square limit eventually constant on
    -- each sample path, so monotone convergence applies directly.
    refine MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone ?_ ?_ ?_
    · intro N
      exact (hF2_int N).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    · filter_upwards with ω
      intro m n hmn
      by_cases hm : T ω ≤ m
      · have hn : T ω ≤ n := le_trans hm hmn
        simp [hF2_eq, hm, hn]
      · by_cases hn : T ω ≤ n
        · simp [hF2_eq, hm, hn]
        · simp [hF2_eq, hm, hn]
    · filter_upwards with ω
      have hEq :
          (fun _ : ℕ ↦ ENNReal.ofReal ((Y ω) ^ 2)) =ᶠ[Filter.atTop]
            fun N ↦ ENNReal.ofReal (F2 N ω) := by
        refine Filter.eventually_atTop.2 ?_
        refine ⟨T ω, ?_⟩
        intro N hN
        simp [hF2_eq, hN]
      exact Filter.Tendsto.congr' hEq tendsto_const_nhds
  have hW1_tendsto :
      ∀ᵐ ω ∂P, Filter.Tendsto (fun N ↦ W1 N ω) Filter.atTop (nhds (T ω : ℝ)) := by
    filter_upwards with ω
    have hEq : (fun _ : ℕ ↦ (T ω : ℝ)) =ᶠ[Filter.atTop] fun N ↦ W1 N ω := by
      refine Filter.eventually_atTop.2 ?_
      refine ⟨T ω, ?_⟩
      intro N hN
      simp [hW1_eq, hN]
    exact Filter.Tendsto.congr' hEq tendsto_const_nhds
  have hW2_tendsto :
      ∀ᵐ ω ∂P, Filter.Tendsto (fun N ↦ W2 N ω) Filter.atTop (nhds ((T ω : ℝ) ^ 2)) := by
    filter_upwards with ω
    have hEq : (fun _ : ℕ ↦ ((T ω : ℝ) ^ 2)) =ᶠ[Filter.atTop] fun N ↦ W2 N ω := by
      refine Filter.eventually_atTop.2 ?_
      refine ⟨T ω, ?_⟩
      intro N hN
      simp [hW2_eq, hN]
    exact Filter.Tendsto.congr' hEq tendsto_const_nhds
  have hW1_bound : ∀ N, ∀ᵐ ω ∂P, ‖W1 N ω‖ ≤ (T ω : ℝ) := by
    intro N
    filter_upwards with ω
    by_cases h : T ω ≤ N
    · simp [hW1_eq N ω, h]
    · simp [hW1_eq N ω, h, Nat.cast_nonneg]
  have hW2_bound : ∀ N, ∀ᵐ ω ∂P, ‖W2 N ω‖ ≤ ((T ω : ℝ) ^ 2) := by
    intro N
    filter_upwards with ω
    by_cases h : T ω ≤ N
    · simp [hW2_eq N ω, h]
    · simp [hW2_eq N ω, h]
  have hW1_integral_tendsto :
      Filter.Tendsto (fun N ↦ ∫ ω, W1 N ω ∂P) Filter.atTop
        (nhds (∫ ω, (T ω : ℝ) ∂P)) := by
    exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun ω ↦ (T ω : ℝ))
      (fun N ↦ (hW1_int N).aestronglyMeasurable) hT_int hW1_bound hW1_tendsto
  have hW2_integral_tendsto :
      Filter.Tendsto (fun N ↦ ∫ ω, W2 N ω ∂P) Filter.atTop
        (nhds (∫ ω, ((T ω : ℝ) ^ 2) ∂P)) := by
    exact MeasureTheory.tendsto_integral_of_dominated_convergence (fun ω ↦ (T ω : ℝ) ^ 2)
      (fun N ↦ (hW2_int N).aestronglyMeasurable) hT_sq_int hW2_bound hW2_tendsto
  let L : ℝ :=
    (∫ ω, (T ω : ℝ) ∂P) * Var[X 1; P] + (∫ ω, ((T ω : ℝ) ^ 2) ∂P) * (∫ ω, X 1 ω ∂P) ^ 2
  have hright_tendsto :
      Filter.Tendsto
        (fun N ↦
          Var[X 1; P] * ∫ ω, W1 N ω ∂P +
            (∫ ω, X 1 ω ∂P) ^ 2 * ∫ ω, W2 N ω ∂P) Filter.atTop (nhds L) := by
    simpa [L, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc] using
      (Filter.Tendsto.const_mul (Var[X 1; P]) hW1_integral_tendsto).add
        (Filter.Tendsto.const_mul ((∫ ω, X 1 ω ∂P) ^ 2) hW2_integral_tendsto)
  have htrunc_lintegral_eq :
      (fun N ↦ ∫⁻ ω, ENNReal.ofReal (F2 N ω) ∂P) =ᶠ[Filter.atTop]
        fun N ↦
          ENNReal.ofReal
            (Var[X 1; P] * ∫ ω, W1 N ω ∂P +
              (∫ ω, X 1 ω ∂P) ^ 2 * ∫ ω, W2 N ω ∂P) := by
    exact Filter.Eventually.of_forall fun N ↦ by
      calc
        ∫⁻ ω, ENNReal.ofReal (F2 N ω) ∂P = ENNReal.ofReal (∫ ω, F2 N ω ∂P) := by
          symm
          exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hF2_int N) (hF2_nonneg N)
        _ = ENNReal.ofReal
              (Var[X 1; P] * ∫ ω, W1 N ω ∂P + (∫ ω, X 1 ω ∂P) ^ 2 * ∫ ω, W2 N ω ∂P) := by
            congr 1
            simpa [F2, W1, W2] using
              integral_sq_stoppedSum_truncation
                P T X hTX_indep hX_indep hX_ident hT_memLp hX1_memLp N
  have hright_ennreal_tendsto :
      Filter.Tendsto
        (fun N ↦
          ENNReal.ofReal
            (Var[X 1; P] * ∫ ω, W1 N ω ∂P +
              (∫ ω, X 1 ω ∂P) ^ 2 * ∫ ω, W2 N ω ∂P)) Filter.atTop
        (nhds (ENNReal.ofReal L)) := by
    exact ENNReal.tendsto_ofReal hright_tendsto
  have h_lintegral_eq :
      ∫⁻ ω, ENNReal.ofReal ((Y ω) ^ 2) ∂P = ENNReal.ofReal L := by
    exact tendsto_nhds_unique
      (Filter.Tendsto.congr' htrunc_lintegral_eq hF2_lintegral_tendsto) hright_ennreal_tendsto
  have hYsq_nonneg : ∀ᵐ ω ∂P, 0 ≤ (Y ω) ^ 2 := by
    exact Filter.Eventually.of_forall fun ω ↦ sq_nonneg (Y ω)
  have hYsq_aesm : AEStronglyMeasurable (fun ω ↦ (Y ω) ^ 2) P := by
    have hY_meas : AEMeasurable Y P := hY_int.aestronglyMeasurable.aemeasurable
    exact (hY_meas.pow_const (2 : ℕ)).aestronglyMeasurable
  have hYsq_hfi : HasFiniteIntegral (fun ω ↦ (Y ω) ^ 2) P := by
    rw [MeasureTheory.hasFiniteIntegral_iff_ofReal hYsq_nonneg, h_lintegral_eq]
    exact ENNReal.ofReal_lt_top
  have hYsq_int : Integrable (fun ω ↦ (Y ω) ^ 2) P := ⟨hYsq_aesm, hYsq_hfi⟩
  have hT_nonneg : 0 ≤ ∫ ω, (T ω : ℝ) ∂P := by
    exact integral_nonneg fun ω ↦ Nat.cast_nonneg (T ω)
  have hTsq_nonneg : 0 ≤ ∫ ω, ((T ω : ℝ) ^ 2) ∂P := by
    exact integral_nonneg fun ω ↦ sq_nonneg ((T ω : ℝ))
  have hL_nonneg : 0 ≤ L := by
    dsimp [L]
    refine add_nonneg ?_ ?_
    · exact mul_nonneg hT_nonneg (variance_nonneg (X 1) P)
    · exact mul_nonneg hTsq_nonneg (sq_nonneg (∫ ω, X 1 ω ∂P))
  have h_second_moment :
      ∫ ω, (Y ω) ^ 2 ∂P = L := by
    have h_ofReal :
        ENNReal.ofReal (∫ ω, (Y ω) ^ 2 ∂P) = ENNReal.ofReal L := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hYsq_int hYsq_nonneg, h_lintegral_eq]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun ω ↦ sq_nonneg (Y ω)) hL_nonneg).1
      h_ofReal
  exact ⟨by simpa [Y] using hYsq_int, by simpa [Y, L, mul_comm, mul_left_comm, mul_assoc] using h_second_moment⟩

-- Proof sketch: combine Wald's identity for the stopped value of `the one-based partial sum` at `T`
-- with the second-moment computation obtained by conditioning on the events `{T = n}`; rewrite
-- `E[S_T^2] - E[S_T]^2` in terms of `Var[T]` and `Var[X 1]`.
/-- The Blackwell–Girshick variance formula for the sum `S_T = ∑_{i=1}^{T} X_i`. If the count
`T` is independent of the entire sequence of independent, identically distributed increments
and its real cast and `X 1` are square-integrable, then `S_T` is square-integrable and has
variance `𝔼[X₁]^2 Var[T] + 𝔼[T] Var[X₁]`. -/
theorem blackwell_girshick_variance_formula (P : Measure Ω) [IsProbabilityMeasure P]
    (T : Ω → ℕ) (X : ℕ → Ω → ℝ)
    (hTX_indep : T ⟂ᵢ[P] (fun ω ↦ fun n ↦ X (n + 1) ω))
    (hX_indep : iIndepFun (fun n ↦ X (n + 1)) P)
    (hX_ident : ∀ n, IdentDistrib (X (n + 1)) (X 1) P P)
    (hT_memLp : MemLp (fun ω ↦ (T ω : ℝ)) 2 P) (hX1_memLp : MemLp (X 1) 2 P) :
    MemLp (stoppedValue (partialSum (fun k ↦ X (k + 1))) (fun ω ↦ (T ω : WithTop ℕ))) 2 P ∧
      Var[stoppedValue (partialSum (fun k ↦ X (k + 1))) (fun ω ↦ (T ω : WithTop ℕ)); P] =
        (P[X 1]) ^ 2 * Var[fun ω ↦ (T ω : ℝ); P] +
          P[fun ω ↦ (T ω : ℝ)] * Var[X 1; P] := by
  let Y : Ω → ℝ := stoppedValue (partialSum (fun k ↦ X (k + 1))) (fun ω ↦ (T ω : WithTop ℕ))
  have hT_int : Integrable (fun ω ↦ (T ω : ℝ)) P := hT_memLp.integrable one_le_two
  have hX1_int : Integrable (X 1) P := hX1_memLp.integrable one_le_two
  obtain ⟨hY_int, hY_mean⟩ :=
    wald_identity P T X hTX_indep hX_ident hT_int hX1_int
  obtain ⟨hYsq_int, hY_second⟩ :=
    integral_sq_stoppedSum
      P T X hTX_indep hX_indep hX_ident hT_memLp hX1_memLp
  have hY_memLp : MemLp Y 2 P := by
    -- Upgrade the stopped sum from `L¹` to `L²` using the computed integrable square.
    exact (MeasureTheory.memLp_two_iff_integrable_sq hY_int.aestronglyMeasurable).2 hYsq_int
  refine ⟨by simpa [Y] using hY_memLp, ?_⟩
  -- Combine the second-moment formula with Wald's identity and rewrite the residual term as
  -- `Var[T]`.
  calc
    Var[Y; P] = P[fun ω ↦ (Y ω) ^ 2] - P[Y] ^ 2 := by
      simpa [Y] using (variance_eq_sub hY_memLp)
    _ = (P[fun ω ↦ (T ω : ℝ)] * Var[X 1; P] +
          P[fun ω ↦ ((T ω : ℝ) ^ 2)] * (P[X 1]) ^ 2) -
        (P[fun ω ↦ (T ω : ℝ)] * P[X 1]) ^ 2 := by
          rw [hY_second, hY_mean]
    _ = (P[X 1]) ^ 2 * (P[fun ω ↦ ((T ω : ℝ) ^ 2)] - P[fun ω ↦ (T ω : ℝ)] ^ 2) +
          P[fun ω ↦ (T ω : ℝ)] * Var[X 1; P] := by
          ring
    _ = (P[X 1]) ^ 2 * Var[fun ω ↦ (T ω : ℝ); P] +
          P[fun ω ↦ (T ω : ℝ)] * Var[X 1; P] := by
          have hVarT :
              Var[fun ω ↦ (T ω : ℝ); P] =
                P[fun ω ↦ ((T ω : ℝ) ^ 2)] - P[fun ω ↦ (T ω : ℝ)] ^ 2 := by
            simpa [Pi.pow_apply] using
              (variance_eq_sub hT_memLp)
          rw [hVarT]

end ProbabilityTheory
