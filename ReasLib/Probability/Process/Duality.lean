/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Duality of stochastic processes

For two process families started at their indexing states, a complex-valued
duality function gives integrable observables by evolving either state
while holding the other fixed. Duality requires the resulting expectations
to agree at every time and initial pair. The relation can be specialized
to a fixed starting state or transferred to the swapped families by
transposing the duality function.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 26.
-/

public section

open MeasureTheory

noncomputable section

universe u v w z

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {Ω' : Type v} [MeasurableSpace Ω']
variable {E : Type w} {E' : Type z}

/-- Two families of `E`-valued and `E'`-valued stochastic processes, started
almost surely from their indexing points and governed by the law families `P` and `Q`, are dual
with duality function `H` when, for every `x`, `y`, and `t ≥ 0`, the observables
`ω ↦ H (X x t ω) y` and `ω ↦ H x (Y y t ω)` are integrable and have the same expectation. -/
structure IsDualWith
    (P : E → ProbabilityMeasure Ω) (X : E → NNReal → Ω → E)
    (Q : E' → ProbabilityMeasure Ω') (Y : E' → NNReal → Ω' → E')
    (H : E → E' → ℂ) : Prop where
  /-- The `X`-family starts from its index point almost surely. -/
  left_initial (x : E) :
    X x 0 =ᵐ[(P x : Measure Ω)] fun _ ↦ x
  /-- The `Y`-family starts from its index point almost surely. -/
  right_initial (y : E') :
    Y y 0 =ᵐ[(Q y : Measure Ω')] fun _ ↦ y
  /-- The left-hand duality observable is integrable under the law of `Xˣ`. -/
  integrable_left (x : E) (y : E') (t : NNReal) :
    Integrable (fun ω ↦ H (X x t ω) y) (P x)
  /-- The right-hand duality observable is integrable under the law of `Yʸ`. -/
  integrable_right (x : E) (y : E') (t : NNReal) :
    Integrable (fun ω ↦ H x (Y y t ω)) (Q y)
  /-- The two duality expectations agree for every initial pair and every nonnegative time. -/
  expectation_eq (x : E) (y : E') (t : NNReal) :
    ∫ ω, H (X x t ω) y ∂(P x) = ∫ ω, H x (Y y t ω) ∂(Q y)

/-- For a process `X` under the probability law `μ` and a fixed reference state `x`, duality with
the family `(Q, Y)` and duality function `H` means that the left and right duality observables
are integrable and have the same expectation at every `y` and `t ≥ 0`. -/
@[expose] def SatisfiesDualityAt
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : NNReal → Ω → E) (x : E)
    (Q : E' → ProbabilityMeasure Ω') (Y : E' → NNReal → Ω' → E')
    (H : E → E' → ℂ) : Prop :=
  ∀ y : E', ∀ t : NNReal,
    Integrable (fun ω ↦ H (X t ω) y) μ ∧
      Integrable (fun ω ↦ H x (Y y t ω)) (Q y) ∧
      ∫ ω, H (X t ω) y ∂μ = ∫ ω, H x (Y y t ω) ∂(Q y)

namespace IsDualWith

/-- A dual family yields the fixed-start duality relation for each chosen initial point. -/
theorem satisfiesDualityAt
    {P : E → ProbabilityMeasure Ω} {X : E → NNReal → Ω → E}
    {Q : E' → ProbabilityMeasure Ω'} {Y : E' → NNReal → Ω' → E'}
    {H : E → E' → ℂ}
    (h : IsDualWith P X Q Y H) (x : E) :
    SatisfiesDualityAt (P x : Measure Ω) (X x) x Q Y H := by
  intro y t
  exact ⟨h.integrable_left x y t, h.integrable_right x y t, h.expectation_eq x y t⟩

/-- Exchanging the two dual process families and transposing the duality function preserves
duality. -/
def swap
    {P : E → ProbabilityMeasure Ω} {X : E → NNReal → Ω → E}
    {Q : E' → ProbabilityMeasure Ω'} {Y : E' → NNReal → Ω' → E'}
    {H : E → E' → ℂ}
    (h : IsDualWith P X Q Y H) : IsDualWith Q Y P X (fun y x ↦ H x y) where
  left_initial := h.right_initial
  right_initial := h.left_initial
  integrable_left y x t := h.integrable_right x y t
  integrable_right y x t := h.integrable_left x y t
  expectation_eq y x t := (h.expectation_eq x y t).symm

end IsDualWith

end ProbabilityTheory
