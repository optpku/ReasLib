/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
-/

module

public import ReasLib.Probability.Convolution.IndependentSum
public import ReasLib.Probability.InfiniteDivisibility
public import Mathlib.Probability.HasLawExists
public import Mathlib.Probability.IdentDistrib

/-!
# Infinite divisibility of random variables

A random variable with values in a measurable additive commutative monoid is
infinitely divisible if, for every positive integer `n`, it has the same law
as a sum of `n` independent identically distributed variables on some probability
space. For measurable random variables, this condition is equivalent to the
existence of a convolution root of every positive integer order for the law.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 16.
-/

public section

open scoped MeasureTheory
open MeasureTheory ProbabilityTheory
open MeasureTheory.ProbabilityMeasure

universe u v

section RandomVariable

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
variable (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → E)

/-- The sum of `n` i.i.d. copies of a law `ν` has law `ν ^ n`. -/
private lemma iidSum_hasLawPow
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : ProbabilityMeasure Ω')
    (ν : ProbabilityMeasure E) (n : ℕ+) (Y : Fin n → Ω' → E)
    (hY_meas : ∀ i, Measurable (Y i))
    (hY_law : ∀ i, HasLaw (Y i) (ν : Measure E) P') (hY_indep : iIndepFun Y P') :
    HasLaw (fun ω ↦ ∑ i, Y i ω) (((ν ^ (n : ℕ) : ProbabilityMeasure E) : Measure E)) P' := by
  -- Proof comment: specialize the finite-set convolution-power lemma to `Finset.univ`.
  simpa using hasLaw_finsetSum_pow P' ν Y hY_meas hY_law hY_indep Finset.univ

/-- An additive measurable-space-valued random variable is infinitely divisible if, for every
positive integer `n`, its law is the law of a sum of `n` i.i.d. random variables on some
probability space. -/
@[expose] def IsInfinitelyDivisibleRandomVariable : Prop :=
  ∀ n : ℕ+, ∃ Ω' : Type (max u v), ∃ _ : MeasurableSpace Ω',
    ∃ P' : ProbabilityMeasure Ω', ∃ ν : ProbabilityMeasure E,
      ∃ Y : Fin n → Ω' → E,
        (∀ i, Measurable (Y i)) ∧
          (∀ i, HasLaw (Y i) ν P') ∧
          iIndepFun Y P' ∧
          IdentDistrib X (fun ω ↦ ∑ i, Y i ω) P P'

-- Proof sketch: one direction pushes the i.i.d. decomposition to the law of `X`; the other
-- direction uses `ProbabilityTheory.exists_iid` to realize each convolution root on a probability
-- space and then sums the coordinate family.
/-- Infinite divisibility of an additive measurable-space-valued random variable is equivalent to
infinite divisibility of its law as a probability measure on its value space. -/
theorem isInfinitelyDivisibleRandomVariable_iff_law_isInfinitelyDivisible
    (hX : Measurable X) :
    IsInfinitelyDivisibleRandomVariable P X ↔
      IsInfinitelyDivisible (ProbabilityMeasure.map ⟨P, inferInstance⟩ hX.aemeasurable) := by
  let μX : ProbabilityMeasure E := ProbabilityMeasure.map ⟨P, inferInstance⟩ hX.aemeasurable
  constructor
  · intro hInfDivX
    refine (show IsInfinitelyDivisible μX from ?_)
    constructor
    intro n
    rcases hInfDivX n with ⟨Ω', _, P', ν, Y, hY_meas, hY_law, hY_indep, hIdent⟩
    refine ⟨ν, ?_⟩
    let hSumLaw := iidSum_hasLawPow (P' := P') (ν := ν) n Y hY_meas hY_law hY_indep
    -- Proof comment: the prescribed i.i.d. decomposition identifies the law of `X` with `ν ^ n`.
    apply ProbabilityMeasure.toMeasure_injective
    calc
      ((ν ^ (n : ℕ) : ProbabilityMeasure E) : Measure E)
          = Measure.map (fun ω ↦ ∑ i, Y i ω) P' := by
              symm
              exact hSumLaw.map_eq
      _ = Measure.map X P := by
            symm
            exact hIdent.map_eq
      _ = (μX : Measure E) := by
            simp [μX, ProbabilityMeasure.toMeasure_map]
  · intro hμ
    have hμ' : IsInfinitelyDivisible μX := by
      simpa [μX] using hμ
    intro n
    rcases hμ'.exists_root n with ⟨ν, hpow⟩
    rcases ProbabilityTheory.exists_iid (ULift.{u} (Fin n)) ((ν : Measure E)) with
      ⟨Ω', _, P', Ylift, hYlift_meas, hYlift_law, hYlift_indep, hPprob⟩
    let P'' : ProbabilityMeasure Ω' := ⟨P', hPprob⟩
    let Y : Fin n → Ω' → E := fun i ω ↦ Ylift ⟨i⟩ ω
    have hY_meas : ∀ i, Measurable (Y i) := by
      intro i
      simpa [Y] using hYlift_meas ⟨i⟩
    have hY_law' : ∀ i, HasLaw (Y i) (ν : Measure E) P'' := by
      intro i
      simpa [P'', Y] using hYlift_law ⟨i⟩
    have hY_indep' : iIndepFun Y P'' := by
      simpa [P'', Y] using
        hYlift_indep.precomp (g := fun i : Fin n ↦ (⟨i⟩ : ULift.{u} (Fin n)))
          (fun _ _ hij => by simpa using hij)
    refine ⟨Ω', inferInstance, P'', ν, Y, hY_meas, ?_, ?_, ?_⟩
    · -- Proof comment: the realized coordinate family has the requested common law.
      exact hY_law'
    · -- Proof comment: the i.i.d. structure survives bundling the ambient measure as a probability
      -- measure.
      exact hY_indep'
    · have hX_law : HasLaw X (μX : Measure E) P := by
        refine ProbabilityTheory.HasLaw.mk hX.aemeasurable ?_
        simp [μX, ProbabilityMeasure.toMeasure_map]
      let hSumPowLaw := iidSum_hasLawPow (P' := P'') (ν := ν) n Y hY_meas hY_law' hY_indep'
      have hSumLaw : HasLaw (fun ω ↦ ∑ i, Y i ω) (μX : Measure E) P'' := by
        refine ProbabilityTheory.HasLaw.mk (by fun_prop) ?_
        calc
          Measure.map (fun ω ↦ ∑ i, Y i ω) P''
              = ((ν ^ (n : ℕ) : ProbabilityMeasure E) : Measure E) := hSumPowLaw.map_eq
          _ = (μX : Measure E) := by
                simpa [μX, ProbabilityMeasure.toMeasure_map] using
                  congrArg (fun η : ProbabilityMeasure E ↦ (η : Measure E)) hpow
      -- Proof comment: both sides now have the same law `μX`, so they are identically
      -- distributed.
      exact hX_law.identDistrib hSumLaw

end RandomVariable
