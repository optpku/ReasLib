/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang, Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Density
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Notation
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import ReasLib.Analysis.Convex.GeometricMean
import ReasLib.MeasureTheory.Function.Integrable
import ReasLib.MeasureTheory.Integral.WithDensity

/-!
# Expectation of real and Euclidean random variables

The expectation of a real random variable can be computed against its law,
or by integrating against its density when one is available. Expectation
is linear on integrable variables, factors over products of independent
integrable real variables, and commutes with coordinate projection for
integrable Euclidean-valued variables.

A real variable is centered when it is integrable and has zero expectation.
For nonnegative integrable variables, Jensen's inequality bounds the
expectation of their weighted geometric mean by the weighted geometric
mean of their expectations.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapters 5 and 7.
-/

public section

open MeasureTheory
open scoped ProbabilityTheory NNReal ENNReal

/-- A real random variable is centered if it is integrable and its expectation is zero. -/
@[expose] def IsCentered {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  Integrable X μ ∧ μ[X] = 0

namespace ProbabilityTheory

/-- The `i`-th coordinate of the expectation of an integrable Euclidean-space-valued function
`X` is the expectation of its `i`-th coordinate function. -/
theorem integral_euclideanSpace_apply
    {Ω : Type*} [MeasurableSpace Ω] {n : Type*} [Fintype n]
    {μ : Measure Ω} {X : Ω → EuclideanSpace ℝ n}
    (hX : Integrable X μ) (i : n) :
    μ[X] i = μ[fun ω ↦ X ω i] := by
  simpa using (EuclideanSpace.proj i).integral_comp_comm hX |>.symm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The expectation of a measurable real random variable equals the integral of the identity
against its pushforward law. -/
theorem integral_eq_integral_map {X : Ω → ℝ} (hX : Measurable X) :
    μ[X] = ∫ x, x ∂(μ.map X) := by
  simpa using (integral_map hX.aemeasurable aestronglyMeasurable_id).symm

/-- If a real random variable under a probability measure has a density with respect to volume,
its expectation is the integral of the identity weighted by that density. -/
theorem integral_eq_integral_pdf [IsProbabilityMeasure μ] {X : Ω → ℝ} [HasPDF X μ] :
    μ[X] = ∫ x, x * (pdf X μ volume x).toReal := by
  symm
  simpa using (pdf.integral_mul_eq_integral : ∫ x, x * (pdf X μ volume x).toReal = μ[X])

/-- If the law of a real random variable under a probability measure is Lebesgue volume weighted
by a measurable nonnegative density, its expectation is the Lebesgue integral of the identity
weighted by that density. -/
theorem integral_eq_integral_mul_density {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {f : ℝ → ℝ≥0} (hf : Measurable f)
    (hX_law : HasLaw X ((volume : Measure ℝ).withDensity (fun x ↦ (f x : ℝ≥0∞))) P) :
    P[X] = ∫ x, x * (f x : ℝ) ∂(volume : Measure ℝ) := by
  calc
    P[X] = ∫ x, x ∂((volume : Measure ℝ).withDensity (fun x ↦ (f x : ℝ≥0∞))) :=
      hX_law.integral_eq
    _ = ∫ x, x * (f x : ℝ) ∂(volume : Measure ℝ) :=
      MeasureTheory.integral_withDensity_eq_integral_mul (μ := volume) hf (fun x : ℝ ↦ x)

/-- For independent integrable real random variables, the expectation of their product is the
product of their expectations. -/
theorem IndepFun.integral_mul_eq_mul_integral_of_integrable {X Y : Ω → ℝ}
    (hXY : X ⟂ᵢ[μ] Y) (hX : Integrable X μ) (hY : Integrable Y μ) :
    μ[X * Y] = μ[X] * μ[Y] :=
  hXY.integral_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable

/-- The expectation of a real linear combination of two integrable random variables is the same
linear combination of their expectations. -/
theorem integral_add_smul (a b : ℝ) {X Y : Ω → ℝ}
    (hX : Integrable X μ) (hY : Integrable Y μ) :
    μ[a • X + b • Y] = a • μ[X] + b • μ[Y] := by
  have hX_smul : ∫ x, (a • X) x ∂μ = a • μ[X] := by
    simpa using hX.integral_smul a
  have hY_smul : ∫ x, (b • Y) x ∂μ = b • μ[Y] := by
    simpa using hY.integral_smul b
  rw [MeasureTheory.integral_add' (hX.smul a) (hY.smul b), hX_smul, hY_smul]

/-- On a probability space, if `α ∈ [0, 1]` and `X` and `Y` are integrable and almost
everywhere nonnegative, the expectation of `X^α Y^(1-α)` is at most the weighted geometric mean
of their expectations. This is Jensen's inequality for the concave weighted geometric mean on the
nonnegative quadrant. -/
theorem integral_weightedGeometricMean_le
    {P : Measure Ω} [IsProbabilityMeasure P] {α : ℝ} {X Y : Ω → ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hX : Integrable X P) (hY : Integrable Y P)
    (hX_nonneg : 0 ≤ᵐ[P] X) (hY_nonneg : 0 ≤ᵐ[P] Y) :
    P[fun ω ↦ (X ω).rpow α * (Y ω).rpow (1 - α)] ≤
      (P[X]).rpow α * (P[Y]).rpow (1 - α) := by
  let s : Set (ℝ × ℝ) := Set.Ici (0 : ℝ) ×ˢ Set.Ici (0 : ℝ)
  let g : ℝ × ℝ → ℝ := fun z ↦ z.1.rpow α * z.2.rpow (1 - α)
  let f : Ω → ℝ × ℝ := fun ω ↦ (X ω, Y ω)
  have h1α0 : 0 ≤ 1 - α := sub_nonneg.2 hα1
  have hfi : Integrable f P := hX.prodMk hY
  have hgc : ContinuousOn g s := by
    -- Each coordinate `rpow` is continuous for nonnegative exponents, so their product is too.
    have hfst : Continuous fun z : ℝ × ℝ ↦ z.1.rpow α :=
      (Real.continuous_rpow_const hα0).comp continuous_fst
    have hsnd : Continuous fun z : ℝ × ℝ ↦ z.2.rpow (1 - α) :=
      (Real.continuous_rpow_const h1α0).comp continuous_snd
    exact (hfst.mul hsnd).continuousOn
  have hsc : IsClosed s := isClosed_Ici.prod isClosed_Ici
  have hfs : ∀ᵐ ω ∂P, f ω ∈ s := by
    filter_upwards [hX_nonneg, hY_nonneg] with ω hXω hYω
    exact ⟨hXω, hYω⟩
  have hgi : Integrable (g ∘ f) P :=
    integrable_weightedGeometricMean hα0 hα1 hX hY hX_nonneg hY_nonneg
  -- Apply Jensen to the random vector `(X, Y)` on the closed convex nonnegative quadrant.
  simpa [g, f, s, integral_pair hX hY] using
    (ConcaveOn.le_map_integral (μ := P) (s := s) (g := g) (f := f)
      (Real.concaveOn_weightedGeometricMean hα0 hα1) hgc hsc hfs hfi hgi)

end ProbabilityTheory
