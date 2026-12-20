/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.Kernel.Basic

/-!
# Markov kernel operators on L²

An operator realizes kernel averaging on the real space `L²(π)` when its
values agree almost everywhere with the row integrals of representatives.
Such a continuous linear operator is unique. Given a realization, existence
of a self-adjoint realization is equivalent to self-adjointness of that
operator.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 19.
-/

public section

open MeasureTheory
open scoped ENNReal MeasureTheory ProbabilityTheory InnerProductSpace

namespace ProbabilityTheory.Kernel

universe u

variable {E : Type u} [MeasurableSpace E]

/-- A continuous linear endomorphism of `L²(π)` realizes kernel averaging along `κ` if every
square-integrable representative `φ` is sent to the `L²(π)` class of `x ↦ ∫ y, φ y ∂κ x`.
Because the condition is required for every representative of an `L²` class, it encodes the
descent of kernel averaging to a genuine operator on `L²(π)` rather than depending on a chosen
coercion `L²(π) → E → ℝ`. -/
@[expose] def IsL2TransitionOperator (κ : Kernel E E) (π : Measure E)
    (T : (E →₂[π] ℝ) →L[ℝ] (E →₂[π] ℝ)) : Prop :=
  ∀ ⦃φ : E → ℝ⦄ (hφ : MemLp φ 2 π), T (hφ.toLp φ) =ᵐ[π] fun x ↦ ∫ y, φ y ∂κ x

/-- Kernel averaging on `L²(π)` admits a self-adjoint realization if there exists a
self-adjoint continuous linear endomorphism realizing the row integral on every
square-integrable representative. -/
@[expose] def HasSelfAdjointL2TransitionOperator (κ : Kernel E E) (π : Measure E) : Prop :=
  ∃ T : (E →₂[π] ℝ) →L[ℝ] (E →₂[π] ℝ), IsL2TransitionOperator κ π T ∧ IsSelfAdjoint T

/-- Any two `L²(π)` realizations of kernel averaging along the same kernel agree. -/
theorem IsL2TransitionOperator.eq
    {κ : Kernel E E} {π : Measure E}
    {T₁ T₂ : (E →₂[π] ℝ) →L[ℝ] (E →₂[π] ℝ)}
    (hT₁ : IsL2TransitionOperator κ π T₁)
    (hT₂ : IsL2TransitionOperator κ π T₂) :
    T₁ = T₂ := by
  ext f
  have h₁ : T₁ f =ᵐ[π] fun x ↦ ∫ y, f y ∂κ x := by
    simpa only [Lp.toLp_coeFn] using hT₁ (Lp.memLp f)
  have h₂ : T₂ f =ᵐ[π] fun x ↦ ∫ y, f y ∂κ x := by
    simpa only [Lp.toLp_coeFn] using hT₂ (Lp.memLp f)
  exact h₁.trans h₂.symm

/-- When a realization of kernel averaging on `L²(π)` is given, a self-adjoint realization
exists exactly when the given realization is self-adjoint. -/
theorem hasSelfAdjointL2TransitionOperator_iff
    {κ : Kernel E E} {π : Measure E}
    {T : (E →₂[π] ℝ) →L[ℝ] (E →₂[π] ℝ)}
    (hT : IsL2TransitionOperator κ π T) :
    HasSelfAdjointL2TransitionOperator κ π ↔ IsSelfAdjoint T :=
  by
    constructor
    · rintro ⟨T', hT', hself'⟩
      -- Proof comment: uniqueness of the `L²(π)` realization identifies every witness with `T`.
      have hEq : T' = T := hT'.eq hT
      simpa [hEq] using hself'
    · intro hself
      exact ⟨T, hT, hself⟩

end ProbabilityTheory.Kernel
