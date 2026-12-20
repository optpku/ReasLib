/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Independence in infinite products of a finite experiment

The coordinate sigma-algebras of the countable product of a finite
experiment's law are jointly independent. When singletons in the
experiment space are measurable, arbitrary choices of coordinate events
are independent. A finite intersection of those events has probability
equal to the product of the corresponding single-coordinate probabilities.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 2.
-/

public section

open Set MeasureTheory

namespace ProbabilityTheory

universe u

/-- In the infinite product of the law `p` of a finite experiment, the pullback
σ-algebras along the natural-number coordinate evaluations are jointly independent. -/
theorem iIndep_eval_infinitePi_toMeasure {E : Type u} [Fintype E]
    [MeasurableSpace E] (p : PMF E) :
    iIndep (fun i : ℕ ↦ MeasurableSpace.comap (Function.eval i) ‹MeasurableSpace E›)
      (Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)) := by
  have h : iIndepFun (fun i (ω : ℕ → E) ↦ id (ω i))
      (Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ p.toMeasure) (X := fun _ ↦ id)
      (fun _ ↦ measurable_id)
  simpa [Function.eval] using h.iIndep

/-- Under the Bernoulli product measure on `E^ℕ` with common law `p`, the probability of a
finite intersection of measurable coordinate events is the product of their probabilities. -/
private theorem infinitePi_toMeasure_eval_preimage_biInter_eq_prod {E : Type u}
    [MeasurableSpace E] [MeasurableSingletonClass E] (p : PMF E) {A : ℕ → Set E}
    (hA : ∀ i, MeasurableSet (A i)) (s : Finset ℕ) :
    Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) (⋂ i ∈ s, Function.eval i ⁻¹' A i) =
      ∏ i ∈ s, Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) (Function.eval i ⁻¹' A i) := by
  have h_indep : iIndepFun (fun i (ω : ℕ → E) ↦ id (ω i))
      (Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)) :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ p.toMeasure) (X := fun _ ↦ id)
      (fun _ ↦ measurable_id)
  simpa [Function.eval] using h_indep.measure_inter_preimage_eq_mul s (fun i _ ↦ hA i)

/-- In the Bernoulli product space of a finite experiment with law `p` and measurable
singletons, the events that coordinate `i` takes a value in `A i` are jointly independent
for any family of subsets `A`. -/
theorem iIndepSet_eval_preimage_infinitePi_toMeasure {E : Type u} [Fintype E]
    [MeasurableSpace E] [MeasurableSingletonClass E] (p : PMF E) (A : ℕ → Set E) :
    iIndepSet (fun i ↦ Function.eval i ⁻¹' A i) (Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)) := by
  have hA : ∀ i, MeasurableSet (A i) := fun i ↦ (Set.toFinite (A i)).measurableSet
  refine (iIndepSet_iff_meas_biInter fun i ↦ (measurable_pi_apply i) (hA i)).2 ?_
  intro s
  exact infinitePi_toMeasure_eval_preimage_biInter_eq_prod p hA s

end ProbabilityTheory
