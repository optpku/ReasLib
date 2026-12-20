/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Convolution
public import Mathlib.Probability.HasLaw

/-!
# Laws of finite sums of independent copies

For a measurable independent family with common law `ν` on an additive
commutative monoid, the law of the sum over a finite set `s` is
`ν ^ s.card` under convolution. The empty sum gives the point mass at
zero, and inserting an index adds one convolution factor.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 16.
-/

public section

open MeasureTheory
open scoped MeasureTheory

namespace ProbabilityTheory

/-- For a measurable independent family whose members all have law `ν`, the sum over a finite set
`s` has law given by the convolution power `ν ^ s.card`. -/
theorem hasLaw_finsetSum_pow
    {E : Type*} [AddCommMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]
    {ι Ω' : Type*} [MeasurableSpace Ω']
    (P' : ProbabilityMeasure Ω') (ν : ProbabilityMeasure E)
    (Y : ι → Ω' → E) (hY_meas : ∀ i, Measurable (Y i))
    (hY_law : ∀ i, HasLaw (Y i) (ν : Measure E) P') (hY_indep : iIndepFun Y P') :
    ∀ s : Finset ι,
      HasLaw (fun ω ↦ ∑ i ∈ s, Y i ω) ((ν ^ s.card : ProbabilityMeasure E) : Measure E) P' := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      -- The empty sum is constantly `0`, whose law is the convolution unit `δ₀`.
      refine HasLaw.mk aemeasurable_const ?_
      simp [ProbabilityMeasure.one_eq_diracProba, diracProba, Measure.map_const]
  | @insert i s hi ih =>
      have hpointwise : (∑ j ∈ s, Y j) = (fun ω ↦ ∑ j ∈ s, Y j ω) := by
        funext ω
        simp only [Finset.sum_apply]
      have hindep : IndepFun (fun ω ↦ ∑ j ∈ s, Y j ω) (Y i) P' :=
        hpointwise ▸ hY_indep.indepFun_finsetSum_of_notMem hY_meas hi
      have hsum : (fun ω ↦ ∑ j ∈ insert i s, Y j ω) =
          (fun ω ↦ (∑ j ∈ s, Y j ω) + Y i ω) := by
        funext ω
        rw [Finset.sum_insert hi, add_comm]
      -- The inserted summand contributes one more convolution factor.
      rw [hsum, Finset.card_insert_of_notMem hi, pow_succ]
      simpa only [ProbabilityMeasure.toMeasure_mul] using hindep.hasLaw_fun_add ih (hY_law i)

end ProbabilityTheory
