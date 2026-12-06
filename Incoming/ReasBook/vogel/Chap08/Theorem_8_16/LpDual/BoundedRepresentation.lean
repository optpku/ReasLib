/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import ReasLib.MeasureTheory.Function.LpDual

/-!
# Integral representation on simple and bounded tests

An integrable density representing a real `Lp` functional on measurable unit indicators
also represents it on simple functions and, for finite exponents, bounded measurable functions.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

universe u

#check (@_root_.ContinuousLinearMap.apply_simpleFunc_eq_integral_of_unitIndicator :
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : ENNReal) [Fact (1 ≤ p)] (ℓ : StrongDual ℝ (Lp ℝ p μ))
    {g : α → ℝ} (hg : Integrable g μ)
    (hrep : ∀ s, MeasurableSet s → ℓ (Lp.unitIndicator μ p s) = ∫ x in s, g x ∂μ)
    (f : SimpleFunc α ℝ),
      ℓ ((f.memLp_of_isFiniteMeasure p μ).toLp f) = ∫ x, f x * g x ∂μ)

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16.LpDual.BoundedRepresentation
   The Radon–Nikodym representation extends to bounded measurable tests for finite exponents.
-/
#check (@_root_.ContinuousLinearMap.apply_bounded_eq_integral_of_unitIndicator :
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ∞) (ℓ : StrongDual ℝ (Lp ℝ p μ))
    {g : α → ℝ} (hg : Integrable g μ)
    (hrep : ∀ s, MeasurableSet s → ℓ (Lp.unitIndicator μ p s) = ∫ x in s, g x ∂μ)
    {f : α → ℝ} (hf : Measurable f) {C : ℝ}
    (hbound : ∀ x, ‖f x‖ ≤ C),
      ℓ ((MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hbound)).toLp f) =
        ∫ x, f x * g x ∂μ)

namespace VariationalRegularization.LpDual

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
  (p : ENNReal) [Fact (1 ≤ p)]

/-- Indicator representation extends algebraically to every simple function. -/
lemma functional_eq_integral_simple (ℓ : StrongDual ℝ (Lp ℝ p μ))
    {g : α → ℝ} (hg : Integrable g μ)
    (hrep : ∀ s, MeasurableSet s → ℓ (Lp.unitIndicator μ p s) = ∫ x in s, g x ∂μ)
    (f : SimpleFunc α ℝ) :
    ℓ ((f.memLp_of_isFiniteMeasure p μ).toLp f) = ∫ x, f x * g x ∂μ :=
  _root_.ContinuousLinearMap.apply_simpleFunc_eq_integral_of_unitIndicator μ p ℓ hg hrep f

/-- Extend the Radon--Nikodym representation to bounded measurable tests.
Both limits use the same uniformly bounded simple approximants. -/
theorem functional_eq_integral_bounded (hp : p ≠ ∞) (ℓ : StrongDual ℝ (Lp ℝ p μ))
    {g : α → ℝ} (hg : Integrable g μ)
    (hrep : ∀ s, MeasurableSet s → ℓ (Lp.unitIndicator μ p s) = ∫ x in s, g x ∂μ)
    {f : α → ℝ} (hf : Measurable f) {C : ℝ}
    (hbound : ∀ x, ‖f x‖ ≤ C) :
    ℓ ((MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hbound)).toLp f) =
      ∫ x, f x * g x ∂μ :=
  _root_.ContinuousLinearMap.apply_bounded_eq_integral_of_unitIndicator μ p hp ℓ hg hrep hf hbound

end VariationalRegularization.LpDual
