module

public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.MeasureTheory.SetSemiring
public import Mathlib.RingTheory.NonUnitalSubring.Defs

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
