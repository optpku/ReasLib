/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Order/DirectedInverseSystem.lean
  StacksCore/Order/JordanHolder.lean
  StacksCore/SetTheory/ZFC/VonNeumann.lean
-/

module

public import Mathlib.Order.DirectedInverseSystem
public import Mathlib.Order.JordanHolder
public import Mathlib.SetTheory.ZFC.VonNeumann
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for sets, inverse systems and composition series -/

add_to_stacks 000C ZFSet.exists_mem_vonNeumann

add_to_stacks 00D4 DirectedSystem

add_to_stacks 0FCK CompositionSeries.jordan_holder
