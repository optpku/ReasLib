/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Kernel.Harmonic
public import ReasLib.Probability.Kernel.Matrix
public import ReasLib.Probability.TransitionMatrix
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Actions of transition matrices on measures and functions

A discrete transition matrix acts on measures by kernel composition and on
real functions by weighted row sums. For stochastic rows, absolute weighted
summability identifies the row sum with the Bochner integral. Invariant
measures satisfy column balance, while harmonic functions satisfy the row
averaging equation. For a chain killed on entering a set, harmonicity uses
the row restricted to the complement.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17 and 19.
-/

public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProbabilityTheory

universe u

variable {E : Type u}

section MeasureAction

variable [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- The left matrix action on a measure `μ` composes it with the discrete kernel of `p`. -/
abbrev measureMatrixAction (μ : Measure E) (p : E → E → ℝ≥0∞) : Measure E :=
  discreteMatrixKernel p ∘ₘ μ

scoped[ProbabilityTheory] infixr:73 " ⋆ₘ " => measureMatrixAction

/-- Expanding `measureMatrixAction` recovers composition with the canonical discrete kernel. -/
@[simp] theorem measureMatrixAction_def (μ : Measure E) (p : E → E → ℝ≥0∞) :
    measureMatrixAction μ p = discreteMatrixKernel p ∘ₘ μ := rfl

/-- On a countable discrete state space, the left action `μ ⋆ₘ p` assigns singleton mass
`∑' y, μ {y} * p y x` to `{x}`. -/
theorem comp_discreteMatrixKernel_apply_singleton_eq_tsum
    [Countable E] (μ : Measure E) (p : E → E → ℝ≥0∞) (x : E) :
    (μ ⋆ₘ p) {x} = ∑' y : E, μ {y} * p y x := by
  -- Expand the measure action into the countable sum of row measures weighted by singleton masses.
  rw [measureMatrixAction_def, Measure.comp_eq_sum_of_countable]
  rw [Measure.sum_apply _ (measurableSet_singleton x)]
  -- Each summand is the singleton mass of the corresponding row of `discreteMatrixKernel p`.
  refine tsum_congr fun y ↦ ?_
  rw [Measure.smul_apply, smul_eq_mul, discreteMatrixKernel_singleton]

end MeasureAction

/-- The row action `p f(x)` is defined at `x` when every weight in the row `y ↦ p x y` is finite
and the defining series converges. -/
@[expose] def matrixFunctionActionConvergesAt (p : E → E → ℝ≥0∞) (f : E → ℝ) (x : E) : Prop :=
  (∀ y : E, p x y ≠ ∞) ∧ Summable (fun y : E ↦ (p x y).toReal * f y)

/-- The right matrix action at `x` sums the products of the real row weights and the values of `f`,
using a witness of finite weights and summability at `x`. -/
@[expose] def matrixFunctionActionAt
    (p : E → E → ℝ≥0∞) (f : E → ℝ) (x : E)
    (_ : matrixFunctionActionConvergesAt p f x) : ℝ :=
  ∑' y : E, (p x y).toReal * f y

/-- The right matrix action on `f` exists when each row has finite weights and a summable series. -/
@[expose] def matrixFunctionActionExists (p : E → E → ℝ≥0∞) (f : E → ℝ) : Prop :=
  ∀ x : E, matrixFunctionActionConvergesAt p f x

/-- Given convergence at every state, the right matrix action on `f` is the function
`x ↦ ∑' y, (p x y).toReal * f y`. -/
@[expose] def matrixFunctionAction
    (p : E → E → ℝ≥0∞) (f : E → ℝ) (hpf : matrixFunctionActionExists p f) : E → ℝ :=
  fun x ↦ matrixFunctionActionAt p f x (hpf x)

scoped[ProbabilityTheory] notation:73 p " ⋆ᶠ[" hpf "] " f => matrixFunctionAction p f hpf

/-- Expanding `matrixFunctionActionAt` recovers the defining rowwise series. -/
@[simp] theorem matrixFunctionActionAt_def
    (p : E → E → ℝ≥0∞) (f : E → ℝ) (x : E)
    (hpf : matrixFunctionActionConvergesAt p f x) :
    matrixFunctionActionAt p f x hpf = ∑' y : E, (p x y).toReal * f y := rfl

/-- The convergence witness for `p f(x)` records that the row weights are finite. -/
theorem matrixFunctionActionConvergesAt.neTop
    (p : E → E → ℝ≥0∞) (f : E → ℝ) (x : E)
    (hpf : matrixFunctionActionConvergesAt p f x) :
    ∀ y : E, p x y ≠ ∞ :=
  hpf.1

/-- The convergence witness for `p f(x)` records summability of the defining row series. -/
theorem matrixFunctionActionConvergesAt.summable
    (p : E → E → ℝ≥0∞) (f : E → ℝ) (x : E)
    (hpf : matrixFunctionActionConvergesAt p f x) :
    Summable (fun y : E ↦ (p x y).toReal * f y) :=
  hpf.2

/-- Expanding `matrixFunctionAction` recovers the witness-indexed pointwise rowwise
series action. -/
@[simp] theorem matrixFunctionAction_def
    (p : E → E → ℝ≥0∞) (f : E → ℝ) (hpf : matrixFunctionActionExists p f) :
    matrixFunctionAction p f hpf = fun x ↦ matrixFunctionActionAt p f x (hpf x) := rfl

/-- At each state, the global right action equals the row action using the global witness at that
state. -/
theorem matrixFunctionAction_spec
    (p : E → E → ℝ≥0∞) (f : E → ℝ) (hpf : matrixFunctionActionExists p f) (x : E) :
    matrixFunctionAction p f hpf x = matrixFunctionActionAt p f x (hpf x) := rfl

/-- Evaluating the right matrix action `p ⋆ᶠ[hpf] f` at `x` recovers the
defining series. -/
@[simp] theorem matrixFunctionAction_apply
    (p : E → E → ℝ≥0∞) (f : E → ℝ) (hpf : matrixFunctionActionExists p f) (x : E) :
    matrixFunctionAction p f hpf x = ∑' y : E, (p x y).toReal * f y := rfl

/-- In a stochastic matrix, weighted norm summability yields finite entries and a summable
real series in the given row. -/
theorem matrixFunctionActionConvergesAt_of_summableNorm
    (p : E → E → ℝ≥0∞) (hp : IsStochasticMatrix p) (f : E → ℝ) (x : E)
    (hpf : Summable (fun y : E ↦ (p x y).toReal * ‖f y‖)) :
    matrixFunctionActionConvergesAt p f x := by
  refine ⟨hp.entry_ne_top x, ?_⟩
  -- Proof comment: absolute convergence of the row implies convergence of the real-valued series.
  have hnorm : Summable (fun y : E ↦ ‖(p x y).toReal * f y‖) := by
    simpa [norm_mul, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg] using hpf
  exact hnorm.of_norm

section IntegralAction

variable [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- The right action by integration sends each state to the Bochner integral of `f` against
its discrete matrix kernel row. -/
abbrev matrixFunctionIntegralAction
    (p : E → E → ℝ≥0∞) (f : E → ℝ) : E → ℝ :=
  fun x ↦ ∫ y, f y ∂ discreteMatrixKernel p x

/-- Expanding `matrixFunctionIntegralAction` recovers the canonical row integral against
`discreteMatrixKernel p`. -/
@[simp] theorem matrixFunctionIntegralAction_def
    (p : E → E → ℝ≥0∞) (f : E → ℝ) :
    matrixFunctionIntegralAction p f = fun x ↦ ∫ y, f y ∂ discreteMatrixKernel p x := rfl

/-- Evaluating `matrixFunctionIntegralAction` at `x` recovers the canonical row integral. -/
@[simp] theorem matrixFunctionIntegralAction_apply
    (p : E → E → ℝ≥0∞) (f : E → ℝ) (x : E) :
    matrixFunctionIntegralAction p f x = ∫ y, f y ∂ discreteMatrixKernel p x := rfl

/-- A stochastic row `y ↦ p x y` defines a probability mass function
whose associated measure is exactly the canonical row measure `discreteMatrixKernel p x`. -/
private theorem discreteMatrixKernelRow_eq_toMeasure
    (p : E → E → ℝ≥0∞) (hp : IsStochasticMatrix p) (x : E) :
    let q : PMF E := ⟨fun y : E ↦ p x y, ENNReal.summable.hasSum_iff.2 (hp x)⟩
    discreteMatrixKernel p x = q.toMeasure := by
  let q : PMF E := ⟨fun y : E ↦ p x y, ENNReal.summable.hasSum_iff.2 (hp x)⟩
  have hq (y : E) : q y = p x y := rfl
  ext s hs
  -- Compare both measures by evaluating them on an arbitrary measurable set.
  rw [discreteMatrixKernel_apply, Measure.sum_apply _ hs]
  change ∑' i : E, (p x i • Measure.dirac i) s = q.toMeasure s
  calc
    ∑' i : E, (p x i • Measure.dirac i) s
        = ∑' i : E, s.indicator (fun y : E ↦ p x y) i := by
            refine tsum_congr fun i ↦ ?_
            by_cases hi : i ∈ s <;> simp [Measure.smul_apply, hi]
    _ = ∑' i : E, s.indicator q i := by
          refine tsum_congr fun i ↦ ?_
          by_cases hi : i ∈ s <;> simp [hi, hq i]
    _ = q.toMeasure s := (q.toMeasure_apply hs).symm

/-- Absolute summability of the row action gives Bochner
integrability of `f` against the row measure `discreteMatrixKernel p x`. -/
private theorem integrable_discreteMatrixKernelRow_of_summableNorm
    (p : E → E → ℝ≥0∞) (hp : IsStochasticMatrix p) (f : E → ℝ) (x : E)
    (hpf : Summable (fun y : E ↦ (p x y).toReal * ‖f y‖)) :
    Integrable f (discreteMatrixKernel p x) := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  -- Compute the norm integral rowwise on the defining Dirac decomposition.
  rw [hasFiniteIntegral_iff_norm, discreteMatrixKernel_apply, lintegral_sum_measure]
  have hterm :
      (fun y : E ↦ ∫⁻ a, ENNReal.ofReal ‖f a‖ ∂p x y • Measure.dirac y) =
        fun y : E ↦ ENNReal.ofReal ((p x y).toReal * ‖f y‖) := by
    funext y
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    have hentry :
        p x y = ENNReal.ofReal (p x y).toReal :=
      (ENNReal.ofReal_toReal (hp.entry_ne_top x y)).symm
    calc
      p x y * ENNReal.ofReal ‖f y‖
          = ENNReal.ofReal (p x y).toReal * ENNReal.ofReal ‖f y‖ := by
            simpa using congrArg (fun t : ℝ≥0∞ ↦ t * ENNReal.ofReal ‖f y‖) hentry
      _ = ENNReal.ofReal ((p x y).toReal * ‖f y‖) := by
            exact
              (show
                  ENNReal.ofReal ((p x y).toReal * ‖f y‖) =
                    ENNReal.ofReal (p x y).toReal * ENNReal.ofReal ‖f y‖ from
                ENNReal.ofReal_mul ENNReal.toReal_nonneg).symm
  rw [hterm, ← ENNReal.ofReal_tsum_of_nonneg
    (fun y ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg (f y))) hpf]
  simp

/-- For a stochastic matrix, the Bochner integral against a row of the discrete matrix kernel
is the series `∑' y, (p x y).toReal * f y` when the weighted norms are summable.
Stochasticity ensures that the weights converted to real numbers are finite. -/
theorem integral_discreteMatrixKernel_eq_tsum
    (p : E → E → ℝ≥0∞) (hp : IsStochasticMatrix p) (f : E → ℝ) (x : E)
    (hpf : Summable (fun y : E ↦ (p x y).toReal * ‖f y‖)) :
    ∫ y, f y ∂ discreteMatrixKernel p x = ∑' y : E, (p x y).toReal * f y := by
  let q : PMF E := ⟨fun y : E ↦ p x y, ENNReal.summable.hasSum_iff.2 (hp x)⟩
  have hq (y : E) : q y = p x y := rfl
  have hrow : discreteMatrixKernel p x = q.toMeasure := by
    simpa [q] using discreteMatrixKernelRow_eq_toMeasure p hp x
  have hint : Integrable f q.toMeasure := by
    simpa [hrow] using integrable_discreteMatrixKernelRow_of_summableNorm p hp f x hpf
  -- Proof comment: rewrite the row kernel as the corresponding `PMF` measure and apply the
  -- standard discrete integral formula there.
  calc
    ∫ y, f y ∂ discreteMatrixKernel p x = ∫ y, f y ∂ q.toMeasure := by rw [hrow]
    _ = ∑' y : E, (q y).toReal • f y := PMF.integral_eq_tsum q f hint
    _ = ∑' y : E, (p x y).toReal * f y := by
      refine tsum_congr fun y ↦ ?_
      rw [hq y, smul_eq_mul]

/-- For a stochastic matrix with summable weighted norms in the row at `x`, the Bochner integral
equals the right action at `x` using the resulting convergence witness. -/
theorem integral_discreteMatrixKernel_eq_matrixFunctionActionAt
    (p : E → E → ℝ≥0∞) (hp : IsStochasticMatrix p) (f : E → ℝ) (x : E)
    (hpf : Summable (fun y : E ↦ (p x y).toReal * ‖f y‖)) :
    ∫ y, f y ∂ discreteMatrixKernel p x =
      matrixFunctionActionAt p f x
        (matrixFunctionActionConvergesAt_of_summableNorm p hp f x hpf) := by
  -- The row action is definitionally the same series.
  simpa [matrixFunctionActionAt_def] using
    integral_discreteMatrixKernel_eq_tsum p hp f x hpf

/-- Harmonicity for a discrete matrix kernel implies absolute summability of each weighted
real row series. -/
theorem IsHarmonic.summable_discreteMatrixKernel_row
    {p : E → E → ℝ≥0∞} {f : E → ℝ} (hf : IsHarmonic (discreteMatrixKernel p) f) (x : E) :
    Summable (fun y : E ↦ (p x y).toReal * f y) := by
  have hint := ((isHarmonic_iff (discreteMatrixKernel p) f).mp hf).1 x
  rw [discreteMatrixKernel_apply] at hint
  have hnorm : Summable (fun y : E ↦ (p x y).toReal * ‖f y‖) := hint.summable_of_dirac
  apply Summable.of_abs
  simpa only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs] using hnorm

/-- A real-valued function is harmonic for the kernel of a stochastic matrix exactly when
each weighted row series is summable and its sum equals the function value at that state. -/
theorem isHarmonic_discreteMatrixKernel_iff_tsum
    (p : E → E → ℝ≥0∞) (hp : IsStochasticMatrix p) (f : E → ℝ) :
    IsHarmonic (discreteMatrixKernel p) f ↔
      ∀ x : E, Summable (fun y : E ↦ (p x y).toReal * f y) ∧
        (∑' y : E, (p x y).toReal * f y) = f x := by
  have rowNormSummable (x : E) (hsum : Summable (fun y : E ↦ (p x y).toReal * f y)) :
      Summable (fun y : E ↦ (p x y).toReal * ‖f y‖) := by
    simpa only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs] using hsum.abs
  constructor
  · intro hf x
    have hsum := hf.summable_discreteMatrixKernel_row x
    have hfix := ((isHarmonic_iff (discreteMatrixKernel p) f).mp hf).2 x
    rw [integral_discreteMatrixKernel_eq_tsum p hp f x (rowNormSummable x hsum)] at hfix
    exact ⟨hsum, hfix.symm⟩
  · intro hf
    refine (isHarmonic_iff (discreteMatrixKernel p) f).mpr ⟨?_, ?_⟩
    · intro x
      exact integrable_discreteMatrixKernelRow_of_summableNorm p hp f x
        (rowNormSummable x (hf x).1)
    · intro x
      rw [integral_discreteMatrixKernel_eq_tsum p hp f x (rowNormSummable x (hf x).1)]
      exact (hf x).2.symm

/-- For a stochastic matrix on a countable discrete measurable space, invariance of a measure
is equivalent to column balance of its singleton masses, and harmonicity of a real function
is equivalent to summable row series whose sums agree with the function pointwise. -/
theorem discreteMatrixKernel_fixedPoint_characterizations [Countable E]
    (p : E → E → ℝ≥0∞) (μ : Measure E) (hp : IsStochasticMatrix p) (f : E → ℝ) :
    (Kernel.Invariant (discreteMatrixKernel p) μ ↔
      ∀ x : E, (∑' y : E, μ {y} * p y x) = μ {x}) ∧
    (IsHarmonic (discreteMatrixKernel p) f ↔
      ∀ x : E, Summable (fun y : E ↦ (p x y).toReal * f y) ∧
        (∑' y : E, (p x y).toReal * f y) = f x) :=
  ⟨discreteMatrixKernel_invariant_iff p μ, isHarmonic_discreteMatrixKernel_iff_tsum p hp f⟩

/-- A real-valued function is harmonic for the matrix chain killed on entering `A` if,
at each state outside `A`, it is integrable against the transition row restricted to
`Aᶜ` and its value equals the integral against that restricted row. -/
@[expose] def IsHarmonicForKilledChain (p : E → E → ℝ≥0∞) (A : Set E) (f : E → ℝ) : Prop :=
  IsHarmonicOutside ((discreteMatrixKernel p).restrict (MeasurableSet.of_discrete (s := Aᶜ))) A f

/-- Harmonicity for the killed chain is equivalent to restricted-row integrability
and the restricted-row integral equation at each state outside `A`. -/
theorem isHarmonicForKilledChain_iff
    (p : E → E → ℝ≥0∞) (A : Set E) (f : E → ℝ) :
    IsHarmonicForKilledChain p A f ↔
      ∀ ⦃x : E⦄, x ∉ A →
        Integrable f ((discreteMatrixKernel p x).restrict Aᶜ) ∧
          f x = ∫ y, f y ∂((discreteMatrixKernel p x).restrict Aᶜ) := by
  simp only [IsHarmonicForKilledChain, isHarmonicOutside_iff, Kernel.restrict_apply]

end IntegralAction

end ProbabilityTheory
