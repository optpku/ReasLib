/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Papers/DFP_wolfe_local/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform.SectionContraction
public import ReasLib.Analysis.Calculus.LocalCutoff.GraphJetTransform.HolonomicFixedSection
public section

open scoped NNReal Topology

universe u v

namespace LocalCutoff.GraphTransform

/-!
This file supplies the small interface shared by orderwise graph-jet operators.
The operator calculation remains source-specific; this module only packages its
pointwise contraction and the holonomic predecessor equation.
-/

variable {α : Type u} {β : Type v}

/-- Supporting fact: a bounded-section operator certificate records the
strict factor and the pointwise distance estimate needed by the sup-metric contraction. -/
structure BoundedSectionContractionCertificate
    [TopologicalSpace α] [Nonempty α]
    [NormedAddCommGroup β] [CompleteSpace β]
    (T : (BoundedContinuousFunction α β) → (BoundedContinuousFunction α β)) : Type max u v where
  contractionFactor : ℝ≥0
  contractionFactor_lt_one : contractionFactor < 1
  dist_apply_le : ∀ f g x,
    dist (T f x) (T g x) ≤ contractionFactor * dist f g

/-- Construct a bounded-section contraction certificate from a strict factor and
its pointwise distance estimate. -/
def BoundedSectionContractionCertificate.of_dist_apply_le_mul
    [TopologicalSpace α] [Nonempty α]
    [NormedAddCommGroup β] [CompleteSpace β]
    {T : (BoundedContinuousFunction α β) → (BoundedContinuousFunction α β)}
    (contractionFactor : ℝ≥0)
    (contractionFactor_lt_one : contractionFactor < 1)
    (dist_apply_le : ∀ f g x,
      dist (T f x) (T g x) ≤ contractionFactor * dist f g) :
    BoundedSectionContractionCertificate T :=
  { contractionFactor
    contractionFactor_lt_one
    dist_apply_le }

/-- Supporting fact: a pointwise bounded-section certificate yields the
canonical `ContractingWith` structure used by Mathlib's fixed-point API. -/
theorem BoundedSectionContractionCertificate.contractingWith
    [TopologicalSpace α] [Nonempty α]
    [NormedAddCommGroup β] [CompleteSpace β]
    {T : (BoundedContinuousFunction α β) → (BoundedContinuousFunction α β)}
    (certificate : BoundedSectionContractionCertificate T) :
    ContractingWith certificate.contractionFactor T := by
  exact BoundedContinuousFunction.contractingWith_of_dist_apply_le_mul
    certificate.contractionFactor_lt_one certificate.dist_apply_le

/-- Supporting infrastructure: the contraction certificate gives existence and uniqueness of a
bounded fixed section, without committing to a source-specific formula for the operator. -/
theorem BoundedSectionContractionCertificate.existsUnique_fixedSection
    [TopologicalSpace α] [Nonempty α]
    [NormedAddCommGroup β] [CompleteSpace β]
    {T : (BoundedContinuousFunction α β) → (BoundedContinuousFunction α β)}
    (certificate : BoundedSectionContractionCertificate T) :
    ∃! f, T f = f := by
  exact BoundedContinuousFunction.existsUnique_fixedPoint_of_dist_apply_le_mul
    certificate.contractionFactor_lt_one certificate.dist_apply_le

/-- Supporting fact: a holonomic top section packages continuity and the
predecessor Taylor coefficient's pointwise derivative equation. -/
structure HolonomicTopSectionData
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ζ : ℝ → X) (r : ℕ) : Type u where
  value : ℝ → (ℝ [×(r - 1 + 1)]→L[ℝ] X)
  continuous_value : Continuous value
  derivative : ∀ u, HasFDerivAt
    (fun y ↦ (ftaylorSeries ℝ ζ y) (r - 1))
    ((value u).curryLeft) u

/-- Construct holonomic top-section data from a continuous section and its
pointwise predecessor derivative equation. -/
def HolonomicTopSectionData.of_continuous_derivative
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (ζ : ℝ → X) (r : ℕ)
    (value : ℝ → (ℝ [×(r - 1 + 1)]→L[ℝ] X))
    (continuous_value : Continuous value)
    (derivative : ∀ u, HasFDerivAt
      (fun y ↦ (ftaylorSeries ℝ ζ y) (r - 1))
      ((value u).curryLeft) u) :
    HolonomicTopSectionData ζ r :=
  { value
    continuous_value
    derivative }

/-- Supporting infrastructure: holonomic predecessor data upgrades a graph by one smoothness
order and identifies the new section with the corresponding iterated derivative. -/
theorem HolonomicTopSectionData.contDiff_succ_and_eq_iteratedFDeriv
    {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ζ : ℝ → X} {r : ℕ}
    (hr : 1 ≤ r)
    (hprev : ContDiff ℝ (r - 1) ζ)
    (data : HolonomicTopSectionData ζ r) :
    ContDiff ℝ r ζ ∧
      ∀ u, data.value u = iteratedFDeriv ℝ (r - 1 + 1) ζ u := by
  exact contDiff_succ_and_topSection_eq_iteratedFDeriv hr hprev data.value
    data.continuous_value data.derivative

end LocalCutoff.GraphTransform

namespace LocalInvariantGraph

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Order-one holonomic data consists of a continuous first section and the pointwise
Fréchet derivative equation for the zeroth Taylor coefficient, with the section curried on the left. -/
structure OrderOneHolonomicSectionData
    (ζ : ℝ → X) : Type u where
  value : ℝ → (ℝ [×1]→L[ℝ] X)
  continuous_value : Continuous value
  derivative : ∀ u, HasFDerivAt
    (fun y ↦ (ftaylorSeries ℝ ζ y) 0)
    ((value u).curryLeft) u

/-- A globally `C^1` graph has a continuous first iterated Fréchet derivative section.
At each point, the left curry of this section is the Fréchet derivative of the zeroth
Taylor coefficient. -/
@[expose] noncomputable def OrderOneHolonomicSectionData.of_contDiff
    {ζ : ℝ → X} (hζ : ContDiff ℝ 1 ζ) : OrderOneHolonomicSectionData ζ where
  value := fun u ↦ iteratedFDeriv ℝ 1 ζ u
  continuous_value := hζ.continuous_iteratedFDeriv' (m := 1)
  derivative := by
    have horder : (0 : ℕ) < (1 : WithTop ℕ∞) := by norm_num
    simpa only [ftaylorSeries] using hζ.ftaylorSeries.fderiv 0 horder

/-- The section constructed from global `C^1` regularity evaluates to the first
iterated Fréchet derivative at each point. -/
theorem OrderOneHolonomicSectionData.of_contDiff_value_apply
    {ζ : ℝ → X} (hζ : ContDiff ℝ 1 ζ) (u : ℝ) :
    (of_contDiff hζ).value u = iteratedFDeriv ℝ 1 ζ u :=
  rfl

/-- The continuous first section and its derivative equation give indexed holonomic
top-section data at order one by retaining the same fields. -/
noncomputable def holonomicTopSectionData_of_orderOne
    {ζ : ℝ → X}
    (data : OrderOneHolonomicSectionData ζ) :
    LocalCutoff.GraphTransform.HolonomicTopSectionData ζ 1 :=
  { value := data.value
    continuous_value := data.continuous_value
    derivative := data.derivative }

end LocalInvariantGraph
