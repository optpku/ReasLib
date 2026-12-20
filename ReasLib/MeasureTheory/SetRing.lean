/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Set.SymmDiff
public import ReasLib.Data.Set.Trace
public import Mathlib.Data.Set.Countable
public import Mathlib.MeasureTheory.SetSemiring
public import Mathlib.RingTheory.NonUnitalSubring.Defs
public import ReasLib.Set.FamilyClosure

/-!
# Rings and σ-rings of sets

A ring of sets is closed under symmetric difference and carries a commutative
nonunital ring structure with symmetric difference as addition and intersection
as multiplication. A σ-ring is a set ring closed under countable unions.
Measurable sets and countable subsets each form a σ-ring, and both set rings
and σ-rings are preserved by taking traces on subsets.
-/

@[expose] public section

open scoped symmDiff BooleanRingOfBooleanAlgebra

namespace MeasureTheory.IsSetRing

universe u

variable {Ω : Type u} {A : Set (Set Ω)}

/-- A ring of sets is closed under symmetric difference. -/
lemma symmDiff_mem (hA : IsSetRing A) {s t : Set Ω} (hs : s ∈ A) (ht : t ∈ A) :
    s ∆ t ∈ A := by
  -- Expand symmetric difference and use closure under set difference and binary union.
  rw [Set.symmDiff_def]
  exact hA.union_mem (hA.sdiff_mem hs ht) (hA.sdiff_mem ht hs)

/-- The non-unital subring of `Set Ω` with carrier the ring of sets `A`. -/
def toNonUnitalSubring (hA : IsSetRing A) : NonUnitalSubring (Set Ω) where
  carrier := A
  zero_mem' := hA.empty_mem
  add_mem' := symmDiff_mem hA
  neg_mem' hs := hs
  mul_mem' := hA.inter_mem

/-- Membership in the non-unital subring attached to a ring of sets is membership in the
underlying family. -/
@[simp] lemma mem_toNonUnitalSubring (hA : IsSetRing A) {s : Set Ω} :
    s ∈ toNonUnitalSubring hA ↔ s ∈ A :=
  Iff.rfl

/-- The members of a ring of sets form a commutative non-unital ring. Addition is symmetric
difference, multiplication is intersection, zero is the empty set, and negation fixes each set. -/
@[implicit_reducible]
def subtypeNonUnitalCommRing (hA : IsSetRing A) :
    NonUnitalCommRing {s : Set Ω // s ∈ A} :=
  (toNonUnitalSubring hA).toNonUnitalCommRing

end MeasureTheory.IsSetRing

namespace MeasureTheory

open Set
open scoped MeasureTheory

universe u

variable {Ω : Type u}

/-- A sigma-ring of sets is a ring of sets that is also closed under countable unions. -/
class IsSetSigmaRing (A : Set (Set Ω)) : Prop extends IsSetRing A where
  iUnion_mem : ∀ s : ℕ → Set Ω, (∀ n : ℕ, s n ∈ A) → (⋃ n : ℕ, s n) ∈ A

/-- The measurable sets of a measurable space form a sigma-ring, closed under binary unions,
set differences, and countable unions, and containing the empty set. -/
instance IsSetSigmaRing.instMeasurableSet (m : MeasurableSpace Ω) :
    IsSetSigmaRing {s : Set Ω | MeasurableSet[m] s} where
  empty_mem := MeasurableSet.empty
  union_mem := by
    intro s t hs ht
    exact MeasurableSet.union hs ht
  sdiff_mem := by
    intro s t hs ht
    exact MeasurableSet.diff hs ht
  iUnion_mem := m.measurableSet_iUnion

/-- The full powerset of `Ω` is a sigma-ring of sets. -/
instance IsSetSigmaRing.instUniv : IsSetSigmaRing (univ : Set (Set Ω)) where
  empty_mem := by simp
  union_mem := by
    intro s t hs ht
    simp
  sdiff_mem := by
    intro s t hs ht
    simp
  iUnion_mem := ReasLib.countableSupClosed_iff_iUnion_mem.mp CountableSupClosed.univ

/-- A family of sets is a sigma-ring if and only if it is a ring of sets closed under
unions of nonempty countable subfamilies. -/
theorem IsSetSigmaRing.iff_isSetRing_and_countableSupClosed {A : Set (Set Ω)} :
    IsSetSigmaRing A ↔ IsSetRing A ∧ CountableSupClosed A := by
  constructor
  · intro hA
    exact ⟨hA.toIsSetRing, ReasLib.countableSupClosed_iff_iUnion_mem.mpr hA.iUnion_mem⟩
  · rintro ⟨hRing, hClosed⟩
    exact
      { toIsSetRing := hRing
        iUnion_mem := ReasLib.countableSupClosed_iff_iUnion_mem.mp hClosed }

/-- The family of countable subsets of a type. -/
def _root_.Set.countableFamily (Ω : Type u) : Set (Set Ω) :=
  {s : Set Ω | s.Countable}

/-- The countable subsets of any type form a sigma-ring. -/
instance IsSetSigmaRing.instCountableFamily {Ω : Type u} :
    IsSetSigmaRing (Set.countableFamily Ω) := by
  refine
    { empty_mem := by simp [Set.countableFamily]
      union_mem := ?_
      sdiff_mem := ?_
      iUnion_mem := ?_ }
  · -- Finite unions of countable sets are countable.
    intro s t hs ht
    simpa [Set.countableFamily] using hs.union ht
  · -- A difference is a subset of its left operand.
    intro s t hs ht
    simpa [Set.countableFamily] using hs.mono sdiff_subset
  · -- Countable unions of countable sets are countable.
    intro s hs
    simpa [Set.countableFamily] using Set.countable_iUnion hs

-- Proof sketch: pull back `∅`, differences, and unions along the subtype inclusion.
/-- Restricting a ring of sets `C` to any subset `A` yields a ring of sets on the subtype `A`. -/
theorem IsSetRing.traceOn (A : Set Ω) (C : Set (Set Ω)) (hC : IsSetRing C) :
    IsSetRing (Set.traceOn C A) := by
  refine
    { empty_mem := ?_
      union_mem := ?_
      sdiff_mem := ?_ }
  · exact mem_traceOn_iff.mpr ⟨∅, hC.empty_mem, by ext x; simp⟩
  · intro s t hs ht
    rcases mem_traceOn_iff.mp hs with ⟨u, hu, rfl⟩
    rcases mem_traceOn_iff.mp ht with ⟨v, hv, rfl⟩
    exact mem_traceOn_iff.mpr ⟨u ∪ v, hC.union_mem hu hv, by ext x; simp⟩
  · intro s t hs ht
    rcases mem_traceOn_iff.mp hs with ⟨u, hu, rfl⟩
    rcases mem_traceOn_iff.mp ht with ⟨v, hv, rfl⟩
    exact mem_traceOn_iff.mpr ⟨u \ v, hC.sdiff_mem hu hv, by ext x; simp⟩

-- Proof sketch: combine preservation of the ring-of-sets axioms under pullback with preservation
-- of countable unions.
/-- Restricting a sigma-ring of sets `C` to any subset `A` yields a sigma-ring on the subtype `A`. -/
theorem IsSetSigmaRing.traceOn (A : Set Ω) (C : Set (Set Ω)) (hC : IsSetSigmaRing C) :
    IsSetSigmaRing (Set.traceOn C A) := by
  refine
    { IsSetRing.traceOn A C hC.toIsSetRing with
      iUnion_mem := ?_ }
  intro s hs
  choose t htC hts using fun n ↦ mem_traceOn_iff.mp (hs n)
  exact mem_traceOn_iff.mpr ⟨⋃ n, t n, hC.iUnion_mem t htC, by
    ext x
    simp [hts]⟩

/-- The trace on any subset of a family with a sigma-ring instance is a sigma-ring. -/
instance IsSetSigmaRing.instTraceOn (A : Set Ω) (C : Set (Set Ω)) [hC : IsSetSigmaRing C] :
    IsSetSigmaRing (Set.traceOn C A) :=
  IsSetSigmaRing.traceOn A C hC

end MeasureTheory
