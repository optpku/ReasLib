/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.MeasureTheory.SetRing
public import ReasLib.MeasureTheory.SetAlgebra
public import ReasLib.MeasureTheory.DynkinSystem

/-!
# Extremal families of sets

The family consisting of the empty set and the whole space, and the
power set of the space, realize the smallest and largest σ-algebras.
On a nonempty space both are set algebras and λ-systems. The family
containing just the empty set is a σ-ring, a ring, and a semiring of
sets. The power set is also a ring and a semiring of sets.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 1.
-/

@[expose] public section

open Set MeasureTheory MeasurableSpace
open scoped MeasureTheory

universe u

/-- The two-set family consisting only of `∅` and the whole space. -/
def Set.trivialFamily (Ω : Type u) : Set (Set Ω) :=
  {∅, univ}

/-- The family consisting only of the empty set. -/
def Set.emptyFamily (Ω : Type u) : Set (Set Ω) :=
  ({∅} : Set (Set Ω))

/-- Realize `{∅, Ω}` as the measurable sets of a measurable space. -/
theorem MeasurableSpace.exists_measurableSet_eq_trivialFamily (Ω : Type u) [Nonempty Ω] :
    ∃ m : MeasurableSpace Ω, {s : Set Ω | MeasurableSet[m] s} = Set.trivialFamily Ω := by
  -- The bottom measurable space has exactly `∅` and `univ` as measurable sets.
  refine ⟨⊥, ?_⟩
  ext s
  simpa [Set.trivialFamily] using
    (MeasurableSpace.measurableSet_bot_iff :
      MeasurableSet[(⊥ : MeasurableSpace Ω)] s ↔ s = ∅ ∨ s = Set.univ)

/-- On a nonempty space, the family `{∅, Ω}` is an algebra of sets. -/
theorem MeasureTheory.isSetAlgebra_trivialFamily (Ω : Type u) [Nonempty Ω] :
    IsSetAlgebra (Set.trivialFamily Ω) := by
  obtain ⟨m, hm⟩ := MeasurableSpace.exists_measurableSet_eq_trivialFamily Ω
  rw [← hm]
  exact isSetAlgebra_measurableSet m

/-- On a nonempty space, the family `{∅, Ω}` is a sigma-algebra. -/
theorem MeasureTheory.isSigmaAlgebra_trivialFamily (Ω : Type u) [Nonempty Ω] :
    MeasureTheory.IsSigmaAlgebra (Set.trivialFamily Ω) := by
  exact MeasurableSpace.exists_measurableSet_eq_trivialFamily Ω

/-- On a nonempty space, the family `{∅, Ω}` is a lambda-system. -/
theorem MeasureTheory.isLambdaSystem_trivialFamily (Ω : Type u) [Nonempty Ω] :
    MeasureTheory.IsLambdaSystem (Set.trivialFamily Ω) :=
  (MeasureTheory.isSigmaAlgebra_trivialFamily Ω).isLambdaSystem

/-- Realize the full powerset as the measurable sets of a measurable space. -/
theorem MeasurableSpace.exists_measurableSet_eq_univ (Ω : Type u) :
    ∃ m : MeasurableSpace Ω, {s : Set Ω | MeasurableSet[m] s} = (univ : Set (Set Ω)) := by
  -- The top measurable space makes every subset measurable.
  refine ⟨⊤, ?_⟩
  ext s
  simp

/-- On a nonempty space, the full powerset is an algebra of sets. -/
theorem MeasureTheory.isSetAlgebra_univ (Ω : Type u) [Nonempty Ω] :
    IsSetAlgebra (univ : Set (Set Ω)) := by
  obtain ⟨m, hm⟩ := MeasurableSpace.exists_measurableSet_eq_univ Ω
  rw [← hm]
  exact isSetAlgebra_measurableSet m

/-- On a nonempty space, the full powerset is a sigma-algebra. -/
theorem MeasureTheory.isSigmaAlgebra_univ (Ω : Type u) [Nonempty Ω] :
    MeasureTheory.IsSigmaAlgebra (univ : Set (Set Ω)) := by
  exact MeasurableSpace.exists_measurableSet_eq_univ Ω

/-- On a nonempty space, the full powerset is a lambda-system. -/
theorem MeasureTheory.isLambdaSystem_univ (Ω : Type u) [Nonempty Ω] :
    MeasureTheory.IsLambdaSystem (univ : Set (Set Ω)) :=
  (MeasureTheory.isSigmaAlgebra_univ Ω).isLambdaSystem

/-- On a nonempty space, the family `{∅}` is a sigma-ring. -/
instance MeasureTheory.IsSetSigmaRing.instEmptyFamily {Ω : Type u} [Nonempty Ω] :
    IsSetSigmaRing (Set.emptyFamily Ω) := by
  refine
    { empty_mem := by simp [Set.emptyFamily]
      union_mem := ?_
      sdiff_mem := ?_
      iUnion_mem := ?_ }
  · -- The only available members are both equal to `∅`.
    intro s t hs ht
    have hs' : s = ∅ := by
      simpa [Set.emptyFamily] using hs
    have ht' : t = ∅ := by
      simpa [Set.emptyFamily] using ht
    simp [Set.emptyFamily, hs', ht']
  · -- Differences of `∅` from `∅` remain empty.
    intro s t hs ht
    have hs' : s = ∅ := by
      simpa [Set.emptyFamily] using hs
    have ht' : t = ∅ := by
      simpa [Set.emptyFamily] using ht
    simp [Set.emptyFamily, hs', ht']
  · -- A countable union of empty sets is still empty.
    intro s hs
    have hs' : ∀ n, s n = ∅ := by
      intro n
      simpa [Set.emptyFamily] using hs n
    have hUnion : (⋃ n, s n : Set Ω) = ∅ := by
      ext x
      simp [hs']
    simp [Set.emptyFamily, hUnion]

/-- On a nonempty space, the family `{∅}` is a ring of sets. -/
theorem MeasureTheory.isSetRing_emptyFamily (Ω : Type u) [Nonempty Ω] :
    IsSetRing (Set.emptyFamily Ω) :=
  (MeasureTheory.IsSetSigmaRing.instEmptyFamily (Ω := Ω)).toIsSetRing

/-- On a nonempty space, the family `{∅}` is a semiring of sets. -/
theorem MeasureTheory.isSetSemiring_emptyFamily (Ω : Type u) [Nonempty Ω] :
    IsSetSemiring (Set.emptyFamily Ω) :=
  (MeasureTheory.isSetRing_emptyFamily Ω).isSetSemiring

/-- On a nonempty space, the full powerset is a ring of sets. -/
theorem MeasureTheory.isSetRing_univ (Ω : Type u) [Nonempty Ω] :
    IsSetRing (univ : Set (Set Ω)) :=
  (MeasureTheory.IsSetSigmaRing.instUniv : IsSetSigmaRing (univ : Set (Set Ω))).toIsSetRing

/-- On a nonempty space, the full powerset is a semiring of sets. -/
theorem MeasureTheory.isSetSemiring_univ (Ω : Type u) [Nonempty Ω] :
    IsSetSemiring (univ : Set (Set Ω)) :=
  (MeasureTheory.isSetRing_univ Ω).isSetSemiring
