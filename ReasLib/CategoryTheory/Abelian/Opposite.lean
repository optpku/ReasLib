/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

/-
Adapted from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b.
Source: https://github.com/AxiomMath/Stacks
Released under Apache 2.0 license as described in LICENSES/Stacks.LICENSE.
  StacksCore/CategoryTheory/Abelian/Opposite.lean
-/

module

public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import ReasLib.CategoryTheory.Preadditive.Opposite
import ReasLib.Tactic.StacksAttribute

/-! # An abelian structure from the opposite category -/

@[expose] public section

add_to_stacks 010A CategoryTheory.instPreadditiveOpposite
add_to_stacks 010A CategoryTheory.instAbelianOpposite

namespace CategoryTheory.Abelian

/-- Transport the abelian structure back along the equivalence with the double
opposite. Choose it explicitly to keep instance search acyclic. -/
@[stacks 010A, implicit_reducible]
noncomputable def ofOpposite (C : Type*) [Category* C] [Abelian Cᵒᵖ] : Abelian C :=
  let := Preadditive.ofOpposite C
  have := Limits.hasFiniteCoproducts_of_opposite (C := C)
  have := Limits.HasFiniteBiproducts.of_hasFiniteCoproducts (C := C)
  abelianOfEquivalence (opOp C)

end CategoryTheory.Abelian
