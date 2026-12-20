/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/RingTheory/Localization/Defs.lean
  StacksCore/RingTheory/Localization/LocalizationLocalization.lean
  StacksCore/Algebra/Module/LocalizedModule/Exact.lean
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.RingTheory.Localization.Defs
public import Mathlib.RingTheory.Localization.LocalizationLocalization
import ReasLib.Tactic.StacksAttribute

/-! # Localization of rings and modules in the Stacks Project

These references attach to results already available in the imported modules.
-/

add_to_stacks 00CO IsLocalization
add_to_stacks 00CP IsLocalization.lift
add_to_stacks 00CQ IsLocalization.subsingleton_iff

add_to_stacks 02C6 IsLocalization.localization_localization_isLocalization

add_to_stacks 00CS LocalizedModule.map_exact
