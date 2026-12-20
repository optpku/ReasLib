/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/GroupTheory/MonoidLocalization/Away.lean
  StacksCore/GroupTheory/MonoidLocalization/Basic.lean
  StacksCore/RingTheory/LocalRing/Basic.lean
  StacksCore/RingTheory/LocalRing/Defs.lean
  StacksCore/RingTheory/LocalRing/MaximalIdeal/Defs.lean
  StacksCore/RingTheory/LocalRing/ResidueField/Defs.lean
  StacksCore/RingTheory/Localization/AtPrime/Basic.lean
  StacksCore/RingTheory/Localization/FractionRing.lean
-/

module

public import Mathlib.GroupTheory.MonoidLocalization.Away
public import Mathlib.GroupTheory.MonoidLocalization.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.LocalRing.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for local rings and localization -/

add_to_stacks 00CO Localization

add_to_stacks 00E9 "(1) ⇒ (4): in a local ring, `x` or `1 - x` is a unit."
  IsLocalRing.isUnit_or_isUnit_one_sub_self
add_to_stacks 00E9 "(4) ⇒ (1): a nontrivial ring in which `x` or `1 - x` is always a unit is
  local." IsLocalRing.of_isUnit_or_isUnit_one_sub_self

add_to_stacks 02C5 "2" Localization.Away
add_to_stacks 02C5 "1" Localization.AtPrime
add_to_stacks 02C5 "3" FractionRing
add_to_stacks 02C5 "4" FractionRing.field

add_to_stacks 07BI "A local ring is a ring with exactly one maximal ideal. Mathlib defines this
  by the equivalent condition that the ring is nontrivial and `a` or `b` is a unit whenever `a +
  b = 1`; see `IsLocalRing.maximal_ideal_unique` for the Stacks wording." IsLocalRing
add_to_stacks 07BI "The maximal ideal `𝔪_R` of a local ring `R`, realised as the ideal of
  nonunits." IsLocalRing.maximalIdeal
add_to_stacks 07BI "The residue field `κ = R/𝔪_R` of a local ring." IsLocalRing.ResidueField
add_to_stacks 07BI "The quotient map `R → R/𝔪_R = κ` onto the residue field." IsLocalRing.residue

add_to_stacks 09FJ FractionRing
add_to_stacks 09FJ "uniqueness is given by IsLocalization.ringHom_ext" IsFractionRing.lift
