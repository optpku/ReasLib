/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.Semicontinuity.Defs
public import ReasLib.Data.EReal.FiniteSum
public import ReasLib.Analysis.Convex.Function

@[expose] public section

open scoped BigOperators

universe u v

noncomputable section

section SeparableSum

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}

/-- The separable sum of a finite dependent family of extended-real-valued functions is the sum of their coordinate values. -/
def separableSum (f : ∀ i, E i → EReal) : ((i : ι) → E i) → EReal :=
  fun x ↦ ∑ i, f i (x i)

/-- Evaluating a separable sum gives the finite sum of the coordinate function values. -/
@[simp] theorem separableSum_apply (f : ∀ i, E i → EReal) (x : (i : ι) → E i) :
    separableSum f x = ∑ i, f i (x i) :=
  rfl

namespace PiLp

/-- The separable sum on a finite L² product evaluates the coordinate functions on the underlying dependent family. -/
abbrev separableSum (f : ∀ i, E i → EReal) : PiLp (2 : ENNReal) E → EReal :=
  fun x ↦ _root_.separableSum f x

/-- Evaluating the separable sum on a finite L² product gives the sum of its coordinate values. -/
@[simp] theorem separableSum_apply (f : ∀ i, E i → EReal) (x : PiLp (2 : ENNReal) E) :
    PiLp.separableSum f x = ∑ i, f i (x i) :=
  rfl

end PiLp

end SeparableSum

section PiLpSeparableSumRegularity

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]
variable [∀ i, InnerProductSpace ℝ (E i)]
variable [∀ i, CompleteSpace (E i)]

namespace PiLp

/-- A separable sum on a finite L² product is proper whenever the same sum on the dependent product is proper. -/
instance instIsProperExtendedRealFunctionSeparableSum
    (f : ∀ i, E i → EReal) [IsProperExtendedRealFunction (_root_.separableSum f)] :
    IsProperExtendedRealFunction (PiLp.separableSum f) := by
  let e := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ E
  let hsum_proper : IsProperExtendedRealFunction (_root_.separableSum f) := inferInstance
  refine
    { ne_bot := ?_
      effective_domain_nonempty := ?_ }
  · intro z
    simpa [PiLp.separableSum, e] using hsum_proper.ne_bot (e z)
  · rcases hsum_proper.effective_domain_nonempty with ⟨z, hz⟩
    refine ⟨e.symm z, ?_⟩
    simpa [PiLp.separableSum, e, mem_effective_domain] using hz

/-- A separable sum on a finite L² product is lower semicontinuous whenever the same sum on the dependent product is lower semicontinuous. -/
instance instFactLowerSemicontinuousSeparableSum
    (f : ∀ i, E i → EReal) [Fact (LowerSemicontinuous (_root_.separableSum f))] :
    Fact (LowerSemicontinuous (PiLp.separableSum f)) := by
  let e := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ E
  let hsum_closed : LowerSemicontinuous (_root_.separableSum f) := Fact.out
  exact ⟨by
    simpa [Function.comp, PiLp.separableSum, e] using hsum_closed.comp e.continuous⟩

/-- A separable sum on a finite L² product is convex whenever the same sum on the dependent product is convex. -/
instance instFactIsConvexFunctionSeparableSum
    (f : ∀ i, E i → EReal) [Fact (is_convex_function (_root_.separableSum f))] :
    Fact (is_convex_function (PiLp.separableSum f)) := by
  let e := PiLp.continuousLinearEquiv (2 : ENNReal) ℝ E
  let hsum_convex : is_convex_function (_root_.separableSum f) := Fact.out
  exact ⟨by
    simpa [PiLp.separableSum, e] using
      is_convex_function_precompose_linearMap_add hsum_convex e.toLinearMap 0⟩

end PiLp

end PiLpSeparableSumRegularity

section SeparableSumProper

variable {ι : Type v} [Fintype ι]
variable {E : ι → Type u}
variable [∀ i, NormedAddCommGroup (E i)]

/-- A finite separable sum is proper whenever every coordinate function is proper. -/
theorem separableSum_proper
    (f : ∀ i, E i → EReal)
    (hf_proper : ∀ i, IsProperExtendedRealFunction (f i)) :
    IsProperExtendedRealFunction (separableSum f) := by
  classical
  refine ⟨?_, ?_⟩
  · intro x
    rw [separableSum_apply]
    exact finset_sum_ne_bot_of_forall_neBot (fun i (_ : Unit) ↦ f i (x i)) Finset.univ
      (fun i _ _ ↦ (hf_proper i).ne_bot (x i)) ()
  · let x : (i : ι) → E i := fun i ↦ Classical.choose (hf_proper i).effective_domain_nonempty
    have hx : ∀ i, x i ∈ effective_domain (f i) := by
      intro i
      exact Classical.choose_spec (hf_proper i).effective_domain_nonempty
    refine ⟨x, ?_⟩
    rw [mem_effective_domain, separableSum_apply]
    exact ereal_sum_lt_top Finset.univ (fun i ↦ f i (x i))
      (fun i _ ↦ mem_effective_domain.mp (hx i))

/-- A finite separable sum of proper coordinate functions is proper. -/
instance instIsProperExtendedRealFunctionSeparableSum
    (f : ∀ i, E i → EReal) [∀ i, IsProperExtendedRealFunction (f i)] :
    IsProperExtendedRealFunction (separableSum f) :=
  separableSum_proper f (fun i ↦ inferInstance)

end SeparableSumProper
