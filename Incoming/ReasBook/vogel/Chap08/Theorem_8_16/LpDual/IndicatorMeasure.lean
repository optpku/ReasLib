/-
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import ReasLib.MeasureTheory.Function.LpIndicator
public import ReasLib.MeasureTheory.Function.LpDual

/-!
# Indicator measures in the real `Lp` duality argument

Unit indicators of measurable sets determine a signed measure from a continuous
linear functional on real `Lp`. Its Radon–Nikodym density represents the
functional on those indicators.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal

universe u

#check (@_root_.MeasureTheory.Lp.unitIndicator :
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : ENNReal), Set α → Lp ℝ p μ)

#check (@_root_.MeasureTheory.Lp.unitIndicator_of_measurable :
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : ENNReal) {s : Set α} (hs : MeasurableSet s),
    Lp.unitIndicator μ p s = indicatorConstLp p hs (measure_ne_top μ s) 1)

#check (@_root_.MeasureTheory.Lp.unitIndicator_empty :
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : ENNReal), Lp.unitIndicator μ p ∅ = 0)

#check (@_root_.MeasureTheory.Lp.unitIndicator_union :
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : ENNReal) {s t : Set α}, MeasurableSet s → MeasurableSet t →
    Disjoint s t → Lp.unitIndicator μ p (s ∪ t) = Lp.unitIndicator μ p s + Lp.unitIndicator μ p t)

#check (@_root_.MeasureTheory.Lp.unitIndicator_finset_biUnion :
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : ENNReal) {s : ℕ → Set α}, (∀ n, MeasurableSet (s n)) →
    Pairwise (Function.onFun Disjoint s) → ∀ F : Finset ℕ,
    Lp.unitIndicator μ p (⋃ n ∈ F, s n) = ∑ n ∈ F, Lp.unitIndicator μ p (s n))

#check (@_root_.MeasureTheory.Lp.hasSum_unitIndicator :
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : ENNReal) [Fact (1 ≤ p)] {s : ℕ → Set α}, (∀ n, MeasurableSet (s n)) →
    Pairwise (Function.onFun Disjoint s) → p ≠ ∞ →
    HasSum (fun n ↦ Lp.unitIndicator μ p (s n)) (Lp.unitIndicator μ p (⋃ n, s n)))

#check (@_root_.ContinuousLinearMap.indicatorSignedMeasure :
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : ENNReal) [Fact (1 ≤ p)], p ≠ ∞ → StrongDual ℝ (Lp ℝ p μ) → SignedMeasure α)

#check (@_root_.ContinuousLinearMap.indicatorSignedMeasure_apply :
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ∞) (ℓ : StrongDual ℝ (Lp ℝ p μ)) (s : Set α),
    ContinuousLinearMap.indicatorSignedMeasure μ p hp ℓ s = ℓ (Lp.unitIndicator μ p s))

#check (@_root_.ContinuousLinearMap.indicatorSignedMeasure_absolutelyContinuous :
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : ENNReal) [Fact (1 ≤ p)] (hp : p ≠ ∞) (ℓ : StrongDual ℝ (Lp ℝ p μ)),
    ContinuousLinearMap.indicatorSignedMeasure μ p hp ℓ ≪ᵥ μ.toENNRealVectorMeasure)

/- vogel | Chap08.Theorem_8_16 | ComputationalMethodsInverseProblems_Vogel_2002.Chap08.Theorem_8_16.LpDual.IndicatorMeasure
   The measurable, integrable Radon–Nikodym density represents the functional on indicators.
-/
#check (@_root_.ContinuousLinearMap.exists_integrable_density_on_indicators :
  ∀ {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (p : ENNReal) [Fact (1 ≤ p)], p ≠ ∞ → ∀ ℓ : StrongDual ℝ (Lp ℝ p μ),
    ∃ g : α → ℝ, Measurable g ∧ Integrable g μ ∧
      ∀ s, MeasurableSet s → ℓ (Lp.unitIndicator μ p s) = ∫ x in s, g x ∂μ)

namespace VariationalRegularization.LpDual

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (p : ENNReal)

/-- The real `Lp` unit indicator, extended by zero on nonmeasurable sets. -/
abbrev indicator (s : Set α) : Lp ℝ p μ := Lp.unitIndicator μ p s

lemma indicator_of_measurable {s : Set α} (hs : MeasurableSet s) :
    indicator μ p s = indicatorConstLp p hs (measure_ne_top μ s) 1 :=
  Lp.unitIndicator_of_measurable μ p hs

variable [Fact (1 ≤ p)]

theorem exists_integrable_density (hp : p ≠ ∞) (ℓ : StrongDual ℝ (Lp ℝ p μ)) :
    ∃ g : α → ℝ, Measurable g ∧ Integrable g μ ∧
      ∀ s, MeasurableSet s → ℓ (indicator μ p s) = ∫ x in s, g x ∂μ :=
  ContinuousLinearMap.exists_integrable_density_on_indicators μ p hp ℓ

end VariationalRegularization.LpDual
