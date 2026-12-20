/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/EssentialFiniteness.lean
  StacksCore/RingTheory/FinitePresentation.lean
  StacksCore/RingTheory/FiniteType.lean
  StacksCore/RingTheory/Finiteness/Defs.lean
  StacksCore/RingTheory/Finiteness/ModuleFinitePresentation.lean
  StacksCore/RingTheory/Flat/Basic.lean
  StacksCore/RingTheory/OrezchProperty.lean
-/

module

public import Mathlib.RingTheory.EssentialFiniteness
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.OrzechProperty
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for finite generation, finite presentation and flatness -/

add_to_stacks 00DJ Module.Flat

add_to_stacks 00F3 RingHom.FinitePresentation
add_to_stacks 00F3 RingHom.FiniteType

add_to_stacks 00F4 RingHom.FinitePresentation.comp
add_to_stacks 00F4 RingHom.FinitePresentation.of_comp_finiteType
add_to_stacks 00F4 RingHom.FiniteType.comp
add_to_stacks 00F4 RingHom.FiniteType.of_comp_finiteType

add_to_stacks 00R2 Algebra.FinitePresentation.ker_fg_of_mvPolynomial

add_to_stacks 0518 "part 1" Module.Finite

add_to_stacks 05G8 OrzechProperty.bijective_of_surjective_endomorphism

add_to_stacks 073Z Module.Finite

add_to_stacks 09FZ "finitely generated field extension" Algebra.EssFiniteType

add_to_stacks 09G3 Module.Finite

add_to_stacks 0BU1 RingHom.Finite.finiteType

add_to_stacks 0D46 RingHom.FiniteType.of_finite
add_to_stacks 0D46 Module.FinitePresentation.of_finite_of_finitePresentation
