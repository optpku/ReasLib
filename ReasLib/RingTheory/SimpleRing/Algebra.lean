/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/SimpleRing/Basic.lean
  StacksCore/RingTheory/SimpleRing/Defs.lean
  StacksCore/RingTheory/SimpleRing/Field.lean
  StacksCore/RingTheory/SimpleModule/Basic.lean
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.SimpleRing.Field
public import Mathlib.RingTheory.SimpleModule.Basic
import ReasLib.Tactic.StacksAttribute

/-!
# Algebra homomorphisms out of simple rings

An algebra homomorphism out of a simple ring is injective, and hence bijective when source
and target are finite-dimensional of the same dimension.

We also provide `IsSimpleRing.toField`, the `Field` structure on a commutative simple ring,
built over the canonical `CommRing` instance so that no instance diamonds arise.
-/

@[expose] public section

add_to_stacks 0741 IsSimpleRing
add_to_stacks 074A IsSimpleRing.isField_center
add_to_stacks 0741 IsSimpleModule
add_to_stacks 0746 "(5) part 1" Module.End.instDivisionRing
add_to_stacks 09FU RingHom.injective

/-- A commutative simple ring is a field: every nonzero element generates the unit ideal.
Built over the canonical `CommRing` instance, so no instance diamonds arise; use as
`letI : Field R := IsSimpleRing.toField R` at use sites. -/
noncomputable abbrev IsSimpleRing.toField (R : Type*) [CommRing R] [IsSimpleRing R] :
    Field R :=
  Field.ofIsUnitOrEqZero fun a ↦ by
    rcases eq_or_ne a 0 with rfl | ha
    · exact Or.inr rfl
    · obtain ⟨b, hb⟩ := ((isSimpleRing_iff_isField R).mp ‹_›).mul_inv_cancel ha
      exact Or.inl ⟨⟨a, b, hb, by rwa [mul_comm] at hb⟩, rfl⟩

variable {F A B : Type*} [Field F] [Ring A] [Algebra F A] [Ring B] [Algebra F B]

/-- An algebra homomorphism from a simple ring to a nontrivial ring is injective. -/
theorem AlgHom.injective_of_isSimpleRing [IsSimpleRing A] [Nontrivial B] (f : A →ₐ[F] B) :
    Function.Injective f :=
  RingHom.injective f.toRingHom

/-- An algebra homomorphism from a simple ring to a nontrivial algebra of the same finite
dimension is bijective. -/
theorem AlgHom.bijective_of_finrank_eq [IsSimpleRing A] [Nontrivial B]
    [FiniteDimensional F A] (f : A →ₐ[F] B)
    (h : Module.finrank F A = Module.finrank F B) : Function.Bijective f :=
  have : Module.Finite F B := Module.finite_of_finrank_pos (h ▸ Module.finrank_pos)
  ⟨f.injective_of_isSimpleRing,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) h).1
      f.injective_of_isSimpleRing⟩
