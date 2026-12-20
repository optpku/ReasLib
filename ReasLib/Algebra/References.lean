/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Algebra/Defs.lean
  StacksCore/Algebra/Algebra/Field/Defs.lean
  StacksCore/Algebra/Algebra/Subalgebra/Disjoint.lean
  StacksCore/Algebra/CharP/Basic.lean
  StacksCore/Algebra/Field/Rat.lean
  StacksCore/Algebra/Field/ZMod.lean
  StacksCore/Algebra/Group/Submonoid/Defs.lean
  StacksCore/Algebra/Group/Units/Hom.lean
  StacksCore/Algebra/Opposites.lean
  StacksCore/Data/ZMod/Defs.lean
-/

module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.Algebra.Opposites
public import Mathlib.Data.ZMod.Defs
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for algebras, units, fields and characteristic -/

add_to_stacks 00CN Submonoid

add_to_stacks 0740 "a skew field is a `DivisionRing`" DivisionRing

add_to_stacks 0743 MulOpposite

add_to_stacks 07BI "A local homomorphism of local rings: `φ(𝔪_R) ⊆ 𝔪_S`. Mathlib states the
  equivalent reflects-units condition, which needs no `IsLocalRing` instance; the equivalence is
  `IsLocalRing.local_hom_TFAE` (tag 07BJ)." IsLocalHom

add_to_stacks 09FG Rat.instField

add_to_stacks 09FH "first part" ZMod.instField
add_to_stacks 09FH "second part" ZMod.card

add_to_stacks 09FR "for the literal formulation of `ringChar R = 0`, use `ringChar.eq_zero`"
  CharP.charP_iff_prime_eq_zero

add_to_stacks 09FV Algebra

add_to_stacks 09ID "The compositum of two `IntermediateField`s is just their supremum" Max.max
