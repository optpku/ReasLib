/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.LConvolution
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Additive convolution of measures

Convolution pushes a product measure forward along addition. It gives a
monoid of probability measures with the Dirac measure at zero as its unit
and is jointly continuous for weak convergence under the stated topological
hypotheses. The module also develops convolution powers for general measures
and multiplication formulas for total mass and for the integral of a
convolution of nonnegative functions.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapters 2 and 14.
-/

@[expose] public section

open scoped ENNReal MeasureTheory

universe u

namespace MeasureTheory
namespace Measure

variable {E : Type u} [AddMonoid E] [MeasurableSpace E]

/-- The `n`-fold additive convolution power of a measure, starting at the Dirac mass at `0`
and convolving on the right by the base measure at each successor. -/
noncomputable def convPow (ν : Measure E) : ℕ → Measure E
  | 0 => dirac 0
  | n + 1 => convPow ν n ∗ ν

/-- The zeroth convolution power is the Dirac mass at `0`. -/
@[simp] theorem convPow_zero (ν : Measure E) : ν.convPow 0 = dirac 0 := rfl

/-- The successor convolution power convolves the previous power with the base measure. -/
theorem convPow_succ (ν : Measure E) (n : ℕ) :
    ν.convPow (n + 1) = ν.convPow n ∗ ν := rfl

/-- Every convolution power of a finite measure is finite. -/
instance isFiniteMeasure_convPow (ν : Measure E) [IsFiniteMeasure ν] (n : ℕ) :
    IsFiniteMeasure (ν.convPow n) := by
  induction n with
  | zero => simpa only [convPow_zero] using (inferInstance : IsFiniteMeasure (dirac (0 : E)))
  | succ n ih =>
      rw [convPow_succ]
      exact @finite_of_finite_conv E _ _ (ν.convPow n) ν ih inferInstance

/-- Scaling an s-finite measure by `c` scales its `n`th convolution power by `c ^ n`. -/
theorem convPow_smul [MeasurableAdd₂ E] (ν : Measure E) [SFinite ν] (c : ℝ≥0∞) (n : ℕ) :
    (c • ν).convPow n = c ^ n • ν.convPow n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [convPow_succ, convPow_succ, ih, pow_succ, conv_smul_right, conv_smul_left]
      simp [smul_smul, mul_comm]

/-- On an additive monoid with measurable addition, the total mass of the convolution is the
product of the total masses whenever the right-hand measure is s-finite. -/
theorem conv_apply_univ [MeasurableAdd₂ E] {μ ν : Measure E} [SFinite ν] :
    (μ ∗ ν) Set.univ = μ Set.univ * ν Set.univ := by
  rw [Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ, Set.preimage_univ,
    ← Set.univ_prod_univ, Measure.prod_prod]

end Measure

/-- For an s-finite left-invariant measure on an additive group with measurable addition and
negation, the lintegral of the convolution of two measurable nonnegative functions equals
the product of their lintegrals. -/
theorem lintegral_lconvolution {G : Type u} [AddGroup G] [MeasurableSpace G] [MeasurableAdd₂ G]
    [MeasurableNeg G] {μ : Measure G} [SFinite μ] [Measure.IsAddLeftInvariant μ]
    {f g : G → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) :
    ∫⁻ x, (f ⋆ₗ[μ] g) x ∂μ = (∫⁻ x, f x ∂μ) * ∫⁻ x, g x ∂μ := by
  have h := congrArg (fun ν : Measure G ↦ ν Set.univ) (conv_withDensity_eq_lconvolution
    (μ := μ) hf hg)
  change (μ.withDensity f ∗ μ.withDensity g) Set.univ =
    μ.withDensity (f ⋆ₗ[μ] g) Set.univ at h
  rw [Measure.conv_apply_univ] at h
  simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h.symm

namespace ProbabilityMeasure

variable {E : Type u} [AddMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]

/-- The convolution of two probability measures is the probability measure whose
underlying measure is the canonical additive convolution of their underlying measures; equivalently,
it is the push-forward of `μ.prod ν` under addition. -/
noncomputable def conv (μ ν : ProbabilityMeasure E) : ProbabilityMeasure E :=
  ⟨μ.toMeasure ∗ ν.toMeasure, by infer_instance⟩

/-- The convolution of probability measures is the push-forward of their product measure under
addition. -/
theorem conv_eq_map (μ ν : ProbabilityMeasure E) :
    μ.conv ν = (μ.prod ν).map (fun p ↦ p.1 + p.2) := by
  apply Subtype.ext
  rfl

/-- Probability measures form a monoid under additive convolution, with unit given by the Dirac
probability measure at `0`. Convolution powers are the ordinary monoid powers. -/
noncomputable instance instMonoid : Monoid (ProbabilityMeasure E) where
  one := diracProba 0
  mul := conv
  mul_assoc μ ν ρ := by
    apply ProbabilityMeasure.toMeasure_injective
    change (((μ : Measure E) ∗ (ν : Measure E)) ∗ (ρ : Measure E)) =
        ((μ : Measure E) ∗ ((ν : Measure E) ∗ (ρ : Measure E)))
    simpa using Measure.conv_assoc (μ : Measure E) (ν : Measure E) (ρ : Measure E)
  one_mul μ := by
    apply ProbabilityMeasure.toMeasure_injective
    change (Measure.dirac 0 ∗ (μ : Measure E)) = (μ : Measure E)
    simp
  mul_one μ := by
    apply ProbabilityMeasure.toMeasure_injective
    change ((μ : Measure E) ∗ Measure.dirac 0) = (μ : Measure E)
    simp
  npow := fun n μ ↦ Nat.recOn n (diracProba 0) fun _ ν ↦ conv ν μ
  npow_zero μ := by
    rfl
  npow_succ n μ := by
    rfl

/-- The unit for probability-measure convolution is the Dirac probability measure at `0`. -/
@[simp]
theorem one_eq_diracProba : (1 : ProbabilityMeasure E) = diracProba 0 := rfl

/-- The underlying measure of the convolution product is the canonical additive convolution of the
underlying measures. -/
@[simp]
theorem toMeasure_mul (μ ν : ProbabilityMeasure E) :
    (μ * ν).toMeasure = μ.toMeasure ∗ ν.toMeasure := rfl

/-- The underlying measure of the convolution of two probability measures is the canonical additive
convolution of their underlying measures. -/
@[simp]
theorem toMeasure_conv (μ ν : ProbabilityMeasure E) :
    (μ.conv ν).toMeasure = μ.toMeasure ∗ ν.toMeasure :=
  toMeasure_mul μ ν

/-- The `n`th convolution power of a Dirac probability measure is the Dirac probability measure
at the `n`-fold additive multiple of its point. -/
theorem diracProba_pow_eq_nsmul (a : E) (n : ℕ) :
    (diracProba a : ProbabilityMeasure E) ^ n = diracProba (n • a) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, ih, succ_nsmul]
      apply ProbabilityMeasure.toMeasure_injective
      rw [toMeasure_mul]
      exact Measure.dirac_conv_dirac (n • a) a

/-- Convolution of probability measures is jointly continuous for weak convergence on a
second-countable pseudometrizable additive monoid with its Borel sigma algebra and continuous
addition. -/
theorem continuous_mul {α : Type u} [AddMonoid α] [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [SecondCountableTopology α]
    [TopologicalSpace.PseudoMetrizableSpace α] [ContinuousAdd α] :
    Continuous (fun p : ProbabilityMeasure α × ProbabilityMeasure α ↦ p.1 * p.2) := by
  -- Convolution is product-measure formation followed by pushforward along addition.
  have hprod :
      Continuous (fun p : ProbabilityMeasure α × ProbabilityMeasure α ↦ p.1.prod p.2) :=
    ProbabilityMeasure.continuous_prod
  have hmap :
      Continuous (fun η : ProbabilityMeasure (α × α) ↦
        η.map (fun p ↦ p.1 + p.2)) :=
    ProbabilityMeasure.continuous_map continuous_add
  change Continuous (fun p : ProbabilityMeasure α × ProbabilityMeasure α ↦ p.1.conv p.2)
  simpa only [Function.comp_def, conv_eq_map] using hmap.comp hprod

end ProbabilityMeasure
end MeasureTheory
