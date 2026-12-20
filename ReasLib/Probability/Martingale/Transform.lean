/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Martingale.Basic
public import ReasLib.Probability.Process.Predictable
public import ReasLib.Probability.Process.StochasticIntegral

/-!
# Discrete-time martingale transforms

The discrete stochastic integral sums the increments of a process weighted
by a locally bounded predictable integrand. Conditional expectation pulls the
predictable coefficient out of each increment. The transform preserves
martingales and, for nonnegative integrands, preserves submartingales and
supermartingales. Conversely, testing against all such integrands characterizes
each property, since the unit integrand recovers the process minus its initial
value.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 9.
-/

public section

open MeasureTheory
open scoped MeasureTheory

universe u

namespace ProbabilityTheory

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}

private theorem condExp_stochasticIntegral_succ_sub [IsFiniteMeasure μ]
    {H X : ℕ → Ω → ℝ} (hH : IsStronglyPredictable ℱ H)
    (hH_bdd : IsLocallyBoundedProcess H) (hX_int : ∀ n, Integrable (X n) μ) (n : ℕ) :
    μ[stochasticIntegral H X (n + 1) - stochasticIntegral H X n | ℱ n] =ᵐ[μ]
      H (n + 1) * μ[X (n + 1) - X n | ℱ n] := by
  have hStep : stochasticIntegral H X (n + 1) - stochasticIntegral H X n =
      H (n + 1) * (X (n + 1) - X n) :=
    funext (stochasticIntegral_succ_sub H X n)
  rw [hStep]
  obtain ⟨C, _, hC⟩ := hH_bdd (n + 1)
  exact condExp_stronglyMeasurable_mul_of_bound (ℱ.le n) (hH.measurable_add_one n)
    ((hX_int (n + 1)).sub (hX_int n)) C
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hC ω)

/-- On a finite measure space, integrating a nonnegative, locally bounded predictable process
against a submartingale gives a submartingale for the same filtration and measure. -/
lemma submartingale_stochasticIntegral [IsFiniteMeasure μ] {X H : ℕ → Ω → ℝ}
    (hX : Submartingale X ℱ μ) (hH : IsStronglyPredictable ℱ H)
    (hH_bdd : IsLocallyBoundedProcess H) (hH_nonneg : ∀ n ω, 0 ≤ H n ω) :
    Submartingale (stochasticIntegral H X) ℱ μ := by
  refine submartingale_of_condExp_sub_nonneg_nat
    (stochasticIntegral_adapted hH hX.stronglyAdapted.adapted).stronglyAdapted
    (stochasticIntegral_integrable hH hH_bdd hX.integrable) fun n ↦ ?_
  filter_upwards [condExp_stochasticIntegral_succ_sub hH hH_bdd hX.integrable n,
    hX.condExp_sub_nonneg n.le_succ] with ω hTransform hIncrement
  rw [hTransform]
  exact mul_nonneg (hH_nonneg (n + 1) ω) hIncrement

/-- On a finite measure space, integrating a locally bounded predictable process against
a martingale gives a martingale for the same filtration and measure. -/
lemma martingale_stochasticIntegral [IsFiniteMeasure μ] {X H : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) (hH : IsStronglyPredictable ℱ H)
    (hH_bdd : IsLocallyBoundedProcess H) :
    Martingale (stochasticIntegral H X) ℱ μ := by
  refine martingale_of_condExp_sub_eq_zero_nat
    (stochasticIntegral_adapted hH hX.stronglyAdapted.adapted).stronglyAdapted
    (stochasticIntegral_integrable hH hH_bdd hX.integrable) fun n ↦ ?_
  have hIncrement : μ[X (n + 1) - X n | ℱ n] =ᵐ[μ] 0 := by
    filter_upwards [condExp_sub (hX.integrable (n + 1)) (hX.integrable n) (ℱ n),
      hX.condExp_ae_eq n.le_succ] with ω hSub hNext
    simpa only [Pi.sub_apply, Pi.zero_apply, hNext,
      condExp_of_stronglyMeasurable (ℱ.le n) (hX.stronglyAdapted n) (hX.integrable n), sub_self]
      using hSub
  filter_upwards [condExp_stochasticIntegral_succ_sub hH hH_bdd hX.integrable n, hIncrement]
    with ω hTransform hZero
  simpa only [Pi.mul_apply, hZero, Pi.zero_apply, mul_zero] using hTransform

/-- On a finite measure space, repeating the integrable initial value of an adapted real
process at every time yields a martingale. -/
lemma martingale_const_initial [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_adapted : Adapted ℱ X) (hX0_int : Integrable (X 0) μ) :
    Martingale (fun _ ↦ X 0) ℱ μ :=
  MeasureTheory.martingale_const_fun ℱ μ (hX_adapted 0).stronglyMeasurable hX0_int

/-- On a finite measure space, an adapted discrete real process with integrable initial value
is a martingale, submartingale, or supermartingale exactly when its stochastic integrals
against all locally bounded predictable integrands have the corresponding property.
The submartingale and supermartingale tests use nonnegative integrands. In each converse,
the unit integrand recovers the process after adding back its initial value. -/
theorem stochasticIntegral_stability [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ}
    (hX_adapted : Adapted ℱ X) (hX0_int : Integrable (X 0) μ) :
    (Martingale X ℱ μ ↔
      ∀ H : ℕ → Ω → ℝ, IsStronglyPredictable ℱ H → IsLocallyBoundedProcess H →
        Martingale (stochasticIntegral H X) ℱ μ) ∧
      (Submartingale X ℱ μ ↔
        ∀ H : ℕ → Ω → ℝ, IsStronglyPredictable ℱ H → IsLocallyBoundedProcess H →
          (∀ n ω, 0 ≤ H n ω) → Submartingale (stochasticIntegral H X) ℱ μ) ∧
      (Supermartingale X ℱ μ ↔
        ∀ H : ℕ → Ω → ℝ, IsStronglyPredictable ℱ H → IsLocallyBoundedProcess H →
          (∀ n ω, 0 ≤ H n ω) → Supermartingale (stochasticIntegral H X) ℱ μ) := by
  have hInitial := martingale_const_initial hX_adapted hX0_int
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro hX H hH hH_bdd
      exact martingale_stochasticIntegral hX hH hH_bdd
    · intro hTransform
      have hIntegral := hTransform (fun _ _ ↦ (1 : ℝ))
        isStronglyPredictable_one isLocallyBoundedProcess_one
      simpa only [stochasticIntegral_one_add_initial] using hIntegral.add hInitial
  · constructor
    · intro hX H hH hH_bdd hH_nonneg
      exact submartingale_stochasticIntegral hX hH hH_bdd hH_nonneg
    · intro hTransform
      have hIntegral := hTransform (fun _ _ ↦ (1 : ℝ))
        isStronglyPredictable_one isLocallyBoundedProcess_one (fun _ _ ↦ zero_le_one)
      simpa only [stochasticIntegral_one_add_initial] using hIntegral.add_martingale hInitial
  · constructor
    · intro hX H hH hH_bdd hH_nonneg
      have hIntegralNeg := submartingale_stochasticIntegral hX.neg hH hH_bdd hH_nonneg
      simpa only [stochasticIntegral_neg_right, neg_neg] using hIntegralNeg.neg
    · intro hTransform
      have hIntegral := hTransform (fun _ _ ↦ (1 : ℝ))
        isStronglyPredictable_one isLocallyBoundedProcess_one (fun _ _ ↦ zero_le_one)
      simpa only [stochasticIntegral_one_add_initial] using hIntegral.add_martingale hInitial

end ProbabilityTheory

namespace MeasureTheory.Martingale

open ProbabilityTheory

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]
variable {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}

/-- On a finite measure space, the discrete stochastic integral of a locally bounded predictable
integrand, of either sign, against a martingale is a submartingale. -/
lemma submartingale_stochasticIntegral [IsFiniteMeasure μ] {X H : ℕ → Ω → ℝ}
    (hX : Martingale X ℱ μ) (hH : IsStronglyPredictable ℱ H)
    (hH_bdd : IsLocallyBoundedProcess H) :
    Submartingale (stochasticIntegral H X) ℱ μ :=
  (martingale_stochasticIntegral hX hH hH_bdd).submartingale

end MeasureTheory.Martingale
