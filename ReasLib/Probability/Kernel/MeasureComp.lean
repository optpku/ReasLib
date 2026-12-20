/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-!
# Composition of measures with Markov kernels

Composing a measure with a kernel integrates the row masses of each measurable
event against the starting measure. The module gives a set-integral formula
for a restricted pushforward and a finite sum formula for singleton masses.
A uniform bound on singleton deviations from a reference law survives
averaging over the starting law. Composition with a Markov kernel also
defines an action on probability measures.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17, 18, and 24.
-/

public section

open ProbabilityTheory
open scoped ProbabilityTheory ENNReal

namespace MeasureTheory.Measure

universe u v

variable {Ω : Type u} [MeasurableSpace Ω] {E : Type v} [MeasurableSpace E]

/-- On a measurable set `A`, the composition of a measure `μ` and a kernel `X` is
the nonnegative integral of the kernel evaluations `X ω A` against `μ`. -/
theorem bind_kernel_apply (μ : Measure Ω) (X : Kernel Ω E) {A : Set E}
    (hA : MeasurableSet A) : (X ∘ₘ μ) A = ∫⁻ ω, X ω A ∂μ :=
  Measure.bind_apply hA X.aemeasurable

/-- The Bochner integral under a measure composed with a kernel is the integral of the
row integrals, provided the function is integrable under the composed measure. -/
theorem integral_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Ω} {κ : Kernel Ω E} {f : E → F} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  rw [comp_eq_comp_const_apply] at hf ⊢
  simpa only [Kernel.const_apply] using Kernel.integral_comp hf

/-- Integrability under a measure composed with a kernel implies integrability of the
row Bochner integral under the mixing measure. -/
theorem integrable_integral_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure Ω} {κ : Kernel Ω E} {f : E → F} (hf : Integrable f (κ ∘ₘ μ)) :
    Integrable (fun x ↦ ∫ y, f y ∂κ x) μ := by
  rw [comp_eq_comp_const_apply] at hf
  simpa only [Kernel.const_apply] using hf.integral_comp

/-- The real mass of a measurable event under a Markov kernel mixed against a restricted
pushforward is the integral of the corresponding row masses over the restricting set. -/
theorem comp_restrictMap_real_eq_setIntegral
    {F : Type*} [MeasurableSpace F]
    (κ : Kernel E F) [IsMarkovKernel κ] (μ : Measure Ω) [IsFiniteMeasure μ]
    {Y : Ω → E} (hY : Measurable Y) {B : Set Ω} (_hB : MeasurableSet B)
    {A : Set F} (hA : MeasurableSet A) :
    (κ ∘ₘ ((μ.restrict B).map Y)).real A = ∫ ω in B, (κ (Y ω)).real A ∂μ := by
  let ν : Measure E := (μ.restrict B).map Y
  have hrow : Measurable fun y ↦ κ y A := κ.measurable_coe hA
  calc
    (κ ∘ₘ ν).real A = (∫⁻ y, κ y A ∂ν).toReal := by
      rw [measureReal_def, bind_kernel_apply ν κ hA]
    _ = ∫ y, (κ y).real A ∂ν :=
      (integral_toReal hrow.aemeasurable (ae_of_all _ fun y ↦ measure_lt_top (κ y) A)).symm
    _ = ∫ ω in B, (κ (Y ω)).real A ∂μ :=
      integral_map hY.aemeasurable hrow.ennreal_toReal.aestronglyMeasurable

/-- On a finite discrete state space, composing a Markov kernel with
an initial law turns singleton masses into the corresponding finite weighted row sum. -/
theorem comp_real_singleton_eq_sum
    {E : Type*} [Fintype E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (μ : ProbabilityMeasure E) (y : E) :
    (κ ∘ₘ (μ : Measure E)).real {y} =
      ∑ x : E, (μ : Measure E).real {x} * (κ x).real {y} := by
  have hsingleton_le_one : ∀ x : E, κ x {y} ≤ 1 := by
    intro x
    simpa using (measure_mono (by simp : ({y} : Set E) ⊆ Set.univ) : κ x {y} ≤ κ x Set.univ)
  have hsingleton_finite : ∀ᵐ x ∂(μ : Measure E), κ x {y} < ∞ := by
    exact ae_of_all _ fun x ↦ lt_of_le_of_lt (hsingleton_le_one x) (by simp)
  have hrow_integrable : Integrable (fun x : E ↦ (κ x).real {y}) (μ : Measure E) := by
    -- Proof comment: singleton masses stay in `[0,1]`, so the row-mass function is integrable.
    refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (ae_of_all _ ?_)
    intro x
    simpa [Real.norm_eq_abs, abs_of_nonneg MeasureTheory.measureReal_nonneg] using
      (MeasureTheory.measureReal_le_one (μ := κ x) (s := ({y} : Set E)))
  -- Proof comment: evaluate the composed law on `{y}` and rewrite the resulting integral as a
  -- finite sum over the discrete initial distribution.
  calc
    (κ ∘ₘ (μ : Measure E)).real {y}
      = (∫⁻ x, κ x {y} ∂(μ : Measure E)).toReal := by
          rw [measureReal_def, Measure.bind_apply (measurableSet_singleton y)
            (Kernel.aemeasurable _)]
    _ = ∫ x, (κ x).real {y} ∂(μ : Measure E) := by
          symm
          simpa [measureReal_def] using
            (integral_toReal (Measurable.of_discrete.aemeasurable) hsingleton_finite)
    _ = ∑ x : E, (μ : Measure E).real {x} * (κ x).real {y} := by
          simpa [smul_eq_mul] using
            (MeasureTheory.integral_fintype
              (μ := (μ : Measure E)) (f := fun x : E ↦ (κ x).real {y}) hrow_integrable)

/-- Subtracting the target singleton mass from a convex combination of
row singleton masses distributes termwise across the finite weights. -/
private theorem comp_singletonGap_sum_eq
    {E : Type*} [Fintype E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (κ : Kernel E E) (μ π : ProbabilityMeasure E) (y : E) :
    (∑ x : E, (μ : Measure E).real {x} * (κ x).real {y}) - (π : Measure E).real {y} =
      ∑ x : E, (μ : Measure E).real {x} * ((κ x).real {y} - (π : Measure E).real {y}) := by
  have hweights_sum :
      ∑ x : E, (μ : Measure E).real {x} = 1 :=
    by simpa using (MeasureTheory.sum_measureReal_singleton (μ := (μ : Measure E)) Finset.univ)
  -- Proof comment: rewrite the target singleton mass using the same weights and then distribute
  -- the subtraction through the finite sum.
  calc
    (∑ x : E, (μ : Measure E).real {x} * (κ x).real {y}) - (π : Measure E).real {y}
      = (∑ x : E, (μ : Measure E).real {x} * (κ x).real {y}) -
          ∑ x : E, (μ : Measure E).real {x} * (π : Measure E).real {y} := by
            have hconst :
                ∑ x : E, (μ : Measure E).real {x} * (π : Measure E).real {y} =
                  (π : Measure E).real {y} * ∑ x : E, (μ : Measure E).real {x} := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl ?_
              intro x hx
              ring
            rw [hconst, hweights_sum, mul_one]
    _ = ∑ x : E,
          ((μ : Measure E).real {x} * (κ x).real {y} -
            (μ : Measure E).real {x} * (π : Measure E).real {y}) := by
            rw [← Finset.sum_sub_distrib]
    _ = ∑ x : E, (μ : Measure E).real {x} * ((κ x).real {y} - (π : Measure E).real {y}) := by
            refine Finset.sum_congr rfl ?_
            intro x hx
            ring

/-- On a finite discrete state space, a row-wise singleton-gap bound
persists after averaging over the starting law. -/
theorem comp_singletonGap_le_of_rowBound
    {E : Type*} [Fintype E] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (μ π : ProbabilityMeasure E) (A : ℝ)
    (hpoint :
      ∀ x y : E, |((κ x).real {y} - (π : Measure E).real {y})| ≤ A) :
    ∀ y : E, |((κ ∘ₘ (μ : Measure E)).real {y} - (π : Measure E).real {y})| ≤ A := by
  intro y
  -- Proof comment: the evolved singleton deviation is a convex combination of the row deviations,
  -- so the row-wise bound survives averaging unchanged.
  calc
    |((κ ∘ₘ (μ : Measure E)).real {y}) - (π : Measure E).real {y}|
      = |∑ x : E, (μ : Measure E).real {x} * ((κ x).real {y} - (π : Measure E).real {y})| := by
          rw [comp_real_singleton_eq_sum (κ := κ) (μ := μ) y,
            comp_singletonGap_sum_eq (κ := κ) (μ := μ) (π := π) y]
    _ ≤ ∑ x : E, |(μ : Measure E).real {x} * ((κ x).real {y} - (π : Measure E).real {y})| := by
          simpa using
            (Finset.abs_sum_le_sum_abs
              (s := (Finset.univ : Finset E))
              (f := fun x : E ↦
                (μ : Measure E).real {x} * ((κ x).real {y} - (π : Measure E).real {y})))
    _ = ∑ x : E, (μ : Measure E).real {x} * |(κ x).real {y} - (π : Measure E).real {y}| := by
          refine Finset.sum_congr rfl ?_
          intro x hx
          rw [abs_mul, abs_of_nonneg MeasureTheory.measureReal_nonneg]
    _ ≤ ∑ x : E, (μ : Measure E).real {x} * A := by
          refine Finset.sum_le_sum ?_
          intro x hx
          gcongr
          exact hpoint x y
    _ = A * ∑ x : E, (μ : Measure E).real {x} := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro x hx
          ring
    _ = A := by
          rw [show (∑ x : E, (μ : Measure E).real {x}) = 1 by
            simpa using (MeasureTheory.sum_measureReal_singleton (μ := (μ : Measure E)) Finset.univ),
            mul_one]

end MeasureTheory.Measure

namespace ProbabilityTheory.Kernel

/-- Every natural power of a Markov endokernel is a Markov kernel. -/
instance instIsMarkovKernelPow {E : Type*} [MeasurableSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ] (n : ℕ) : IsMarkovKernel (κ ^ n) := by
  induction n with
  | zero =>
      rw [pow_zero]
      exact (inferInstance : IsMarkovKernel (Kernel.id : Kernel E E))
  | succ n ih =>
      rw [Kernel.pow_add, pow_one]
      exact @Kernel.IsMarkovKernel.comp _ _ _ _ _ _ (κ ^ n) ih κ inferInstance

open MeasureTheory

universe u v

variable {α : Type u} {β : Type v} [MeasurableSpace α] [MeasurableSpace β]

/-- Evolve the probability law `μ` by the Markov kernel `κ`. -/
@[expose] noncomputable def compProbabilityMeasure (κ : Kernel α β) [IsMarkovKernel κ]
    (μ : ProbabilityMeasure α) : ProbabilityMeasure β :=
  ⟨κ ∘ₘ (μ : Measure α), inferInstance⟩

/-- The underlying measure of the evolved probability law is measure-kernel composition. -/
theorem compProbabilityMeasure_toMeasure (κ : Kernel α β) [IsMarkovKernel κ]
    (μ : ProbabilityMeasure α) :
    (compProbabilityMeasure κ μ : Measure β) = κ ∘ₘ (μ : Measure α) := rfl

end ProbabilityTheory.Kernel
