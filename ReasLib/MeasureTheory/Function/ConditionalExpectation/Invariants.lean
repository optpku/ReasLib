/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import ReasLib.Dynamics.Ergodic.Function

/-!
# Conditional expectation onto the invariant σ-algebra

Conditioning on the invariant σ-algebra of a transformation gives a pointwise
invariant function. Under ergodicity on a probability space, the conditional
expectation of an integrable observable is almost surely its integral.
Subtracting the invariant conditional expectation gives an observable whose
conditional expectation vanishes and whose integral over every invariant
measurable event is zero.
-/

public section

open Filter

namespace MeasureTheory

universe u

variable {Ω : Type u} [MeasurableSpace Ω]
variable {P : Measure Ω} [IsProbabilityMeasure P]
variable {τ : Ω → Ω} {f g : Ω → ℝ}

/-- Under ergodicity, the conditional expectation onto the invariant σ-algebra is almost
surely constant. -/
private theorem condExp_invariants_ae_eq_const_of_ergodic
    (hτ : Ergodic τ P) :
    ∃ c : ℝ, P[f | MeasurableSpace.invariants τ] =ᵐ[P] fun _ ↦ c := by
  -- The conditional expectation is measurable for the invariant σ-algebra.
  have hmeas : Measurable[MeasurableSpace.invariants τ] P[f | MeasurableSpace.invariants τ] :=
    StronglyMeasurable.measurable stronglyMeasurable_condExp
  exact
    (MeasureTheory.ergodic_iff_ae_eq_const_of_measurable_invariants P hτ.toMeasurePreserving).mp hτ hmeas

/-- If the invariant conditional expectation of an integrable observable is almost surely
constant on a probability space, that constant is the integral of the observable. -/
private theorem condExp_invariants_const_eq_integral
    {c : ℝ} (_hf : Integrable f P)
    (hc : P[f | MeasurableSpace.invariants τ] =ᵐ[P] fun _ ↦ c) :
    c = ∫ ω, f ω ∂P := by
  -- integrate the almost-sure constant identification and then use the
  -- conditional-expectation integral identity on the invariant σ-algebra.
  calc
    c = ∫ ω, (fun _ : Ω ↦ c) ω ∂P := by
      simp
    _ = ∫ ω, P[f | MeasurableSpace.invariants τ] ω ∂P := by
      symm
      exact integral_congr_ae hc
    _ = ∫ ω, f ω ∂P := by
      simpa using integral_condExp (μ := P) (m := MeasurableSpace.invariants τ)
        (hm := MeasurableSpace.invariants_le τ) (f := f)

/-- Under ergodicity, the conditional expectation of an integrable observable onto the
invariant σ-algebra is almost surely equal to its integral. -/
theorem condExp_invariants_ae_eq_integral_of_ergodic
    (hτ : Ergodic τ P) (hf : Integrable f P) :
    P[f | MeasurableSpace.invariants τ] =ᵐ[P] fun _ ↦ ∫ ω, f ω ∂P := by
  -- combine the almost-sure constancy from ergodicity with the integral
  -- characterization of that constant.
  rcases condExp_invariants_ae_eq_const_of_ergodic (P := P) (τ := τ) (f := f) hτ with ⟨c, hc⟩
  have hc' : c = ∫ ω, f ω ∂P :=
    condExp_invariants_const_eq_integral (P := P) (τ := τ) (f := f) hf hc
  filter_upwards [hc] with ω hω
  simpa [hc'] using hω

/-- The conditional expectation onto the invariant σ-algebra of `τ` is pointwise invariant
under composition with `τ`. -/
theorem condExp_invariants_comp_eq
    (τ : Ω → Ω) (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → ℝ) :
    P[f | MeasurableSpace.invariants τ] ∘ τ = P[f | MeasurableSpace.invariants τ] := by
  -- Measurability for the invariant σ-algebra gives pointwise invariance.
  exact MeasurableSpace.comp_eq_of_measurable_invariants
    (StronglyMeasurable.measurable stronglyMeasurable_condExp)

/-- Subtracting the invariant conditional expectation from an integrable observable yields
an observable whose invariant conditional expectation vanishes almost surely. -/
theorem condExp_invariants_sub_condExp_ae_eq_zero
    (hf : Integrable f P) :
    P[fun ω ↦ f ω - P[f | MeasurableSpace.invariants τ] ω
      | MeasurableSpace.invariants τ] =ᵐ[P] 0 := by
  -- subtract the conditional expectation from itself after applying
  -- `condExp_sub` and the idempotence of conditional expectation.
  have hcondInt : Integrable P[f | MeasurableSpace.invariants τ] P := integrable_condExp
  have hself :
      P[P[f | MeasurableSpace.invariants τ] | MeasurableSpace.invariants τ] =ᵐ[P]
        P[f | MeasurableSpace.invariants τ] :=
    condExp_of_aestronglyMeasurable' (MeasurableSpace.invariants_le τ)
      (StronglyMeasurable.aestronglyMeasurable stronglyMeasurable_condExp) hcondInt
  refine (condExp_sub hf hcondInt (MeasurableSpace.invariants τ)).trans ?_
  refine (EventuallyEq.sub EventuallyEq.rfl hself).trans ?_
  filter_upwards with ω
  simp

/-- An integrable observable with vanishing invariant conditional expectation has zero
integral on every event measurable for the invariant σ-algebra. -/
theorem setIntegral_eq_zero_of_condExp_invariants_ae_eq_zero
    (hg : Integrable g P)
    (hzero : P[g | MeasurableSpace.invariants τ] =ᵐ[P] 0)
    {s : Set Ω} (hs : MeasurableSet[MeasurableSpace.invariants τ] s) :
    ∫ ω in s, g ω ∂P = 0 := by
  -- move the set integral to the conditional expectation and then use the
  -- almost-sure zero hypothesis.
  calc
    ∫ ω in s, g ω ∂P = ∫ ω in s, P[g | MeasurableSpace.invariants τ] ω ∂P := by
      symm
      exact setIntegral_condExp (hm := MeasurableSpace.invariants_le τ) hg hs
    _ = 0 := by
      exact setIntegral_eq_zero_of_ae_eq_zero <| hzero.mono fun _ hx _ ↦ hx

end MeasureTheory
