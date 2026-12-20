/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/Algebra/Homology/DerivedCategory/Ext/Basic.lean
  StacksCore/Algebra/Homology/DerivedCategory/Ext/ExactSequences.lean
  StacksCore/Algebra/Homology/DerivedCategory/Ext/Map.lean
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import ReasLib.Tactic.StacksAttribute

/-! # Stacks Project references for Ext groups and their exact sequences -/

add_to_stacks 010K CategoryTheory.Abelian.Ext

add_to_stacks 010L CategoryTheory.Abelian.extFunctor

add_to_stacks 010O CategoryTheory.Abelian.Ext.mapExactFunctor

add_to_stacks 05E2 CategoryTheory.Abelian.Ext.covariantSequence_exact

add_to_stacks 05E3 CategoryTheory.Abelian.Ext.contravariantSequence_exact
