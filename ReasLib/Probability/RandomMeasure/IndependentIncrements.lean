/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Defs

/-!
# Independent increments of random measures

A random measure has independent increments if its masses on every finite
family of pairwise disjoint measurable sets are jointly independent. The
module defines this property for measure-valued maps and for kernels. For
measure-valued maps, restriction to a measurable set preserves the property
because intersecting the evaluation sets with that set preserves disjointness.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 24.
-/

public section

open MeasureTheory

universe u v

namespace ProbabilityTheory.Kernel

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E]

/-- A kernel `X` has independent increments under the probability law `P` if, for every
finite family of pairwise disjoint measurable sets, the random variables obtained by evaluating
`X` on those sets are jointly independent under `P`. -/
@[expose]
def HasIndependentIncrements (X : Kernel Ω E) (P : ProbabilityMeasure Ω) : Prop :=
  ∀ n, ∀ A : Fin n → Set E,
    (∀ i, MeasurableSet (A i)) →
    (Set.univ : Set (Fin n)).PairwiseDisjoint A →
    _root_.ProbabilityTheory.iIndepFun (fun i ω ↦ X ω (A i)) (P : Measure Ω)

/-- If `X` has independent increments under `P`, then its evaluations on a `Fin n` family
of measurable sets with pairwise disjoint values are jointly independent under `P`. -/
theorem HasIndependentIncrements.iIndepFun_eval_fin
    {X : Kernel Ω E} {P : ProbabilityMeasure Ω}
    (hX : HasIndependentIncrements X P) (A : Fin n → Set E)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j ↦ Disjoint (A i) (A j))) :
    _root_.ProbabilityTheory.iIndepFun (fun i ω ↦ X ω (A i)) (P : Measure Ω) := by
  have hpairwiseDisjoint : (Set.univ : Set (Fin n)).PairwiseDisjoint A := by
    simpa [Set.PairwiseDisjoint, Set.pairwise_univ, Function.onFun] using hdisj
  exact hX n A hA hpairwiseDisjoint

end ProbabilityTheory.Kernel

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω]
variable {E : Type v} [MeasurableSpace E]

/-- A measure-valued map `X` has independent increments under `P` if its evaluations on every
finite family of pairwise disjoint measurable sets are jointly independent under `P`. -/
@[expose]
def HasIndependentIncrements (P : ProbabilityMeasure Ω) (X : Ω → Measure E) : Prop :=
  ∀ n, ∀ A : Fin n → Set E,
    (∀ i, MeasurableSet (A i)) →
    Pairwise (fun i j ↦ Disjoint (A i) (A j)) →
    iIndepFun (fun i ω ↦ X ω (A i)) (P : Measure Ω)

/-- Restriction to a measurable set preserves independent increments. -/
lemma HasIndependentIncrements.restrict
    {P : ProbabilityMeasure Ω} {X : Ω → Measure E}
    (hX_indep : HasIndependentIncrements P X) {K : Set E} (hK : MeasurableSet K) :
    HasIndependentIncrements P (fun ω ↦ (X ω).restrict K) := by
  intro n A hA hdisj
  -- Proof comment: the restricted increments are evaluations on the pairwise disjoint sets
  -- `A i ∩ K`, so the original independent-increments hypothesis applies directly.
  simpa [Measure.restrict_apply, hA] using
    hX_indep n (fun i ↦ A i ∩ K) (fun i ↦ (hA i).inter hK) <| by
      intro i j hij
      exact (hdisj hij).mono_left Set.inter_subset_left |>.mono_right Set.inter_subset_left

end ProbabilityTheory
