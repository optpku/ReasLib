/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Concentration.Hoeffding
import ReasLib.Probability.Concentration.Chernoff
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Azuma's inequality for martingales

For a real discrete-time martingale with almost surely bounded increments, a conditional
exponential estimate controls each step. Starting at zero, iteration bounds the
moment-generating function at time `n` by that of a centered Gaussian whose variance
is the sum of the squared increment bounds through time `n`. This yields the two-sided
Azuma tail bound for the absolute value of the martingale.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 9.
-/

public section

open ProbabilityTheory
open scoped BigOperators ProbabilityTheory

namespace MeasureTheory.Martingale

universe u

variable {Ω : Type u} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
section

variable {ℱ : Filtration ℕ m0}

/-- Martingale increments have conditional expectation zero with respect
to the present filtration level. -/
private lemma condExp_increment_eq_zero [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (n : ℕ) :
    μ[(fun ω ↦ M (n + 1) ω - M n ω) | ℱ n] =ᵐ[μ] 0 := by
  -- Rewrite the increment conditional expectation by linearity and collapse each term with the
  -- martingale property.
  calc
    μ[(fun ω ↦ M (n + 1) ω - M n ω) | ℱ n] =ᵐ[μ]
        μ[M (n + 1) | ℱ n] - μ[M n | ℱ n] := by
      exact condExp_sub (hM.integrable (n + 1)) (hM.integrable n) (ℱ n)
    _ =ᵐ[μ] M n - M n := by
      exact (hM.condExp_ae_eq (show n ≤ n + 1 by omega)).sub (hM.condExp_ae_eq le_rfl)
    _ =ᵐ[μ] 0 := by
      simp

/-- A bounded martingale increment lies in the symmetric interval
`[-c (n + 1), c (n + 1)]` almost surely. -/
private lemma increment_mem_Icc [IsProbabilityMeasure μ] {M : ℕ → Ω → ℝ} (c : ℕ → NNReal)
    (hinc : ∀ n, ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c (n + 1)) (n : ℕ) :
    ∀ᵐ ω ∂μ, M (n + 1) ω - M n ω ∈ Set.Icc (-(c (n + 1) : ℝ)) (c (n + 1) : ℝ) := by
  -- Rewrite the absolute-value bound as the standard two-sided interval membership needed later for
  -- exponential integrability.
  filter_upwards [hinc n] with ω hω
  simpa [Set.mem_Icc] using (abs_le.mp hω)

end

variable [IsProbabilityMeasure μ]
variable {ℱ : Filtration ℕ m0}

/-- For a martingale with increments bounded by `c`, exponential integrability at time `n`
extends to time `n + 1`. The conditional exponential moment given `ℱ n` is bounded by
the time-`n` exponential times the Gaussian factor for the increment bound `c (n + 1)`. -/
lemma integrable_exp_mul_succ_and_condExp_le {M : ℕ → Ω → ℝ} (hM : Martingale M ℱ μ) (c : ℕ → NNReal)
    (hinc : ∀ n, ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c (n + 1)) (n : ℕ) (t : ℝ)
    (hExpMn_int : Integrable (fun ω ↦ Real.exp (t * M n ω)) μ) :
    Integrable (fun ω ↦ Real.exp (t * M (n + 1) ω)) μ ∧
      μ[fun ω ↦ Real.exp (t * M (n + 1) ω) | ℱ n] ≤ᵐ[μ]
        fun ω ↦ Real.exp (t * M n ω) *
          Real.exp ((t ^ 2 / 2) * ((c (n + 1) : ℝ) ^ 2)) := by
  let Δ : Ω → ℝ := fun ω ↦ M (n + 1) ω - M n ω
  have hΔ_int : Integrable Δ μ := (hM.integrable (n + 1)).sub (hM.integrable n)
  have hΔ_zero : μ[Δ | ℱ n] =ᵐ[μ] 0 := by
    simpa [Δ] using condExp_increment_eq_zero hM n
  have hΔ_mem : ∀ᵐ ω ∂μ, Δ ω ∈ Set.Icc (-(c (n + 1) : ℝ)) (c (n + 1) : ℝ) := by
    simpa [Δ] using increment_mem_Icc c hinc n
  have hExpΔ_int : Integrable (fun ω ↦ Real.exp (t * Δ ω)) μ :=
    integrable_exp_mul_of_mem_Icc hΔ_int.aestronglyMeasurable.aemeasurable hΔ_mem
  have hExpΔ_sm : AEStronglyMeasurable (fun ω ↦ Real.exp (t * Δ ω)) μ :=
    hExpΔ_int.aestronglyMeasurable
  have hExpΔ_bdd :
      ∀ᵐ ω ∂μ, ‖Real.exp (t * Δ ω)‖ ≤ Real.exp (|t| * (c (n + 1) : ℝ)) := by
    filter_upwards [hΔ_mem] with ω hω
    have hbound : t * Δ ω ≤ |t| * (c (n + 1) : ℝ) := by
      have habs : |Δ ω| ≤ (c (n + 1) : ℝ) := abs_le.mpr hω
      calc
        t * Δ ω ≤ |t * Δ ω| := le_abs_self _
        _ = |t| * |Δ ω| := by rw [abs_mul]
        _ ≤ |t| * (c (n + 1) : ℝ) := by gcongr
    have hexp : Real.exp (t * Δ ω) ≤ Real.exp (|t| * (c (n + 1) : ℝ)) :=
      Real.exp_le_exp.mpr hbound
    simpa [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le] using hexp
  have hProd_int :
      Integrable (fun ω ↦ Real.exp (t * M n ω) * Real.exp (t * Δ ω)) μ :=
    hExpMn_int.mul_bdd hExpΔ_sm hExpΔ_bdd
  have hsplit :
      (fun ω ↦ Real.exp (t * M (n + 1) ω)) =
        fun ω ↦ Real.exp (t * M n ω) * Real.exp (t * Δ ω) := by
    funext ω
    dsimp [Δ]
    have hrewrite : t * M (n + 1) ω = t * M n ω + t * (M (n + 1) ω - M n ω) := by ring
    rw [hrewrite, Real.exp_add]
  have hExpMn1_int : Integrable (fun ω ↦ Real.exp (t * M (n + 1) ω)) μ := by
    simpa [hsplit] using hProd_int
  have hFactor_sm : StronglyMeasurable[ℱ n] (fun ω ↦ Real.exp (t * M n ω)) := by
    exact Real.continuous_exp.comp_stronglyMeasurable ((hM.stronglyMeasurable n).const_mul t)
  have hpull :
      μ[fun ω ↦ Real.exp (t * M n ω) * Real.exp (t * Δ ω) | ℱ n] =ᵐ[μ]
        (fun ω ↦ Real.exp (t * M n ω)) * μ[fun ω ↦ Real.exp (t * Δ ω) | ℱ n] := by
    exact condExp_mul_of_stronglyMeasurable_left hFactor_sm hProd_int hExpΔ_int
  have hΔ_cond :
      μ[fun ω ↦ Real.exp (t * Δ ω) | ℱ n] ≤ᵐ[μ] fun _ : Ω ↦ Real.cosh (t * (c (n + 1) : ℝ)) :=
    condExp_exp_mul_le_cosh_of_mem_Icc_of_condExp_eq_zero (m := ℱ n) (ℱ.le n) (c (n + 1)) t
      hΔ_int hΔ_zero hΔ_mem
  have hGaussian :
      Real.cosh (t * (c (n + 1) : ℝ)) ≤
        Real.exp ((t ^ 2 / 2) * ((c (n + 1) : ℝ) ^ 2)) := by
    have hsquare : (t * (c (n + 1) : ℝ)) ^ 2 / 2 = (t ^ 2 / 2) * (c (n + 1) : ℝ) ^ 2 := by
      ring
    rw [← hsquare]
    exact Real.cosh_le_exp_half_sq (t * (c (n + 1) : ℝ))
  refine ⟨hExpMn1_int, ?_⟩
  have hcongr :
      μ[fun ω ↦ Real.exp (t * M (n + 1) ω) | ℱ n] =ᵐ[μ]
        μ[fun ω ↦ Real.exp (t * M n ω) * Real.exp (t * Δ ω) | ℱ n] := by
    apply condExp_congr_ae
    exact Filter.Eventually.of_forall fun ω ↦ by rw [hsplit]
  filter_upwards [hcongr, hpull, hΔ_cond] with ω hωcongr hωpull hωΔ
  rw [hωcongr, hωpull]
  have hfac_nonneg : 0 ≤ Real.exp (t * M n ω) := by positivity
  exact mul_le_mul_of_nonneg_left (hωΔ.trans hGaussian) hfac_nonneg

/-- Bounded-difference martingales have integrable exponentials and the
corresponding Gaussian mgf bound at every time. -/
lemma integrable_exp_mul_and_mgf_le_of_bounded_increments {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (hM0 : M 0 = 0) (c : ℕ → NNReal)
    (hinc : ∀ n, ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c (n + 1)) :
    ∀ n : ℕ,
      ∀ t : ℝ,
        Integrable (fun ω ↦ Real.exp (t * M n ω)) μ ∧
          mgf (M n) μ t ≤
            Real.exp ((t ^ 2 / 2) * ∑ k ∈ Finset.Icc 1 n, ((c k : ℝ)) ^ 2) := by
  intro n
  induction n with
  | zero =>
      intro t
      constructor
      · -- The initial value is identically zero, so the exponential moment is the constant `1`.
        simp [hM0]
      · -- The base variance sum is empty, so the mgf bound is exact.
        simp [mgf, hM0]
  | succ n ihn =>
      intro t
      rcases ihn t with ⟨hExpMn_int, hmgfMn⟩
      rcases integrable_exp_mul_succ_and_condExp_le hM c hinc n t hExpMn_int with
        ⟨hExpMn1_int, hcond_step⟩
      have hright_int :
          Integrable (fun ω ↦ Real.exp (t * M n ω) *
            Real.exp ((t ^ 2 / 2) * ((c (n + 1) : ℝ) ^ 2))) μ :=
        hExpMn_int.mul_const _
      constructor
      · exact hExpMn1_int
      · -- Integrate the one-step conditional inequality and append the new variance term.
        calc
          mgf (M (n + 1)) μ t = ∫ ω, Real.exp (t * M (n + 1) ω) ∂μ := rfl
          _ = ∫ ω, μ[fun ω ↦ Real.exp (t * M (n + 1) ω) | ℱ n] ω ∂μ := by
            symm
            exact integral_condExp (ℱ.le n)
          _ ≤ ∫ ω, Real.exp (t * M n ω) *
              Real.exp ((t ^ 2 / 2) * ((c (n + 1) : ℝ) ^ 2)) ∂μ :=
            integral_mono_ae integrable_condExp hright_int hcond_step
          _ = mgf (M n) μ t * Real.exp ((t ^ 2 / 2) * ((c (n + 1) : ℝ) ^ 2)) := by
            rw [mgf, integral_mul_const]
          _ ≤ Real.exp ((t ^ 2 / 2) * ∑ k ∈ Finset.Icc 1 n, ((c k : ℝ)) ^ 2) *
              Real.exp ((t ^ 2 / 2) * ((c (n + 1) : ℝ) ^ 2)) := by
            gcongr
          _ = Real.exp
              (((t ^ 2 / 2) * ∑ k ∈ Finset.Icc 1 n, ((c k : ℝ)) ^ 2) +
                ((t ^ 2 / 2) * ((c (n + 1) : ℝ) ^ 2))) := by
            rw [← Real.exp_add]
          _ = Real.exp ((t ^ 2 / 2) * ∑ k ∈ Finset.Icc 1 (n + 1), ((c k : ℝ)) ^ 2) := by
            congr 1
            rw [Finset.sum_Icc_succ_top (show 1 ≤ n + 1 by omega)]
            ring

/-- The MGF of a martingale starting at zero with almost surely bounded increments is bounded
by the Gaussian MGF with variance given by the sum of squared increment bounds. -/
theorem mgf_le_exp_half_mul_sum_sq_of_bounded_increments {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (hM0 : M 0 = 0) (c : ℕ → NNReal)
    (hinc : ∀ n, ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c (n + 1)) :
    ∀ n : ℕ,
      ∀ t : ℝ,
        mgf (M n) μ t ≤
          Real.exp ((t ^ 2 / 2) * ∑ k ∈ Finset.Icc 1 n, ((c k : ℝ)) ^ 2) :=
by
  intro n t
  exact (integrable_exp_mul_and_mgf_le_of_bounded_increments hM hM0 c hinc n t).2

/-- Azuma's two-sided inequality for a martingale starting at zero with almost surely bounded
increments. The denominator of the Gaussian tail exponent is twice the sum of the squared
increment bounds up to time `n`. -/
theorem measure_abs_ge_le_azuma_of_bounded_increments {M : ℕ → Ω → ℝ}
    (hM : Martingale M ℱ μ) (hM0 : M 0 = 0) (c : ℕ → NNReal)
    (hinc : ∀ n, ∀ᵐ ω ∂μ, |M (n + 1) ω - M n ω| ≤ c (n + 1)) :
    ∀ n : ℕ,
      ∀ ε : ℝ,
        0 ≤ ε →
          μ.real {ω | ε ≤ |M n ω|} ≤
            2 * Real.exp (-ε ^ 2 / (2 * ∑ k ∈ Finset.Icc 1 n, ((c k : ℝ)) ^ 2)) :=
by
  intro n ε hε
  let S : ℝ := ∑ k ∈ Finset.Icc 1 n, ((c k : ℝ)) ^ 2
  by_cases hS : S = 0
  · -- In the zero-variance branch, the right-hand side is exactly `2`, so the trivial
    -- probability bound is enough.
    calc
      μ.real {ω | ε ≤ |M n ω|} ≤ μ.real (Set.univ : Set Ω) := by
        refine MeasureTheory.measureReal_mono ?_
        intro ω _
        simp
      _ = 1 := by simp
      _ ≤ 2 := by norm_num
      _ = 2 * Real.exp (-ε ^ 2 / (2 * S)) := by simp [S, hS]
  · have hS_nonneg : 0 ≤ S := by
      dsimp [S]
      exact Finset.sum_nonneg fun k hk ↦ sq_nonneg (c k : ℝ)
    have hinc_neg : ∀ k, ∀ᵐ ω ∂μ, |(-M) (k + 1) ω - (-M) k ω| ≤ c (k + 1) := by
      intro k
      filter_upwards [hinc k] with ω hω
      have hω' : |M k ω - M (k + 1) ω| ≤ c (k + 1) := by
        simpa [abs_sub_comm] using hω
      simpa [Pi.neg_apply, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hω'
    let t : ℝ := ε / S
    have ht : 0 ≤ t := by
      exact div_nonneg hε hS_nonneg
    have hpos :=
      integrable_exp_mul_and_mgf_le_of_bounded_increments hM hM0 c hinc n t
    have hneg :=
      integrable_exp_mul_and_mgf_le_of_bounded_increments (M := -M) hM.neg
        (by simp [hM0]) c hinc_neg n t
    have htail :
        μ.real {ω | ε ≤ |M n ω|} ≤
          Real.exp (-t * ε) * (mgf (M n) μ t + mgf (-M n) μ t) :=
      measure_abs_ge_le_exp_mul_mgf_add_mgf_neg (X := M n) (μ := μ) ht hpos.1
        (by simpa using hneg.1)
    have hmul :
        Real.exp (-t * ε) *
            (Real.exp ((t ^ 2 / 2) * S) + Real.exp ((t ^ 2 / 2) * S)) =
          2 * Real.exp (-t * ε + (t ^ 2 / 2) * S) := by
      rw [Real.exp_add]
      ring
    have hopt : -t * ε + (t ^ 2 / 2) * S = -ε ^ 2 / (2 * S) := by
      dsimp [t]
      field_simp [hS]
      ring
    -- Apply the mgf bound to both `M n` and `-M n`, then optimize the free parameter.
    calc
      μ.real {ω | ε ≤ |M n ω|} ≤
          Real.exp (-t * ε) * (mgf (M n) μ t + mgf (-M n) μ t) := htail
      _ ≤ Real.exp (-t * ε) *
          (Real.exp ((t ^ 2 / 2) * S) + Real.exp ((t ^ 2 / 2) * S)) := by
        gcongr
        · exact hpos.2
        · exact hneg.2
      _ = 2 * Real.exp (-t * ε + (t ^ 2 / 2) * S) := hmul
      _ = 2 * Real.exp (-ε ^ 2 / (2 * S)) := by rw [hopt]

end MeasureTheory.Martingale
