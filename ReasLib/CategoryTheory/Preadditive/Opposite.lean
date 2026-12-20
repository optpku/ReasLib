/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Integration reference: https://github.com/AxiomMath/Stacks
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Preadditive.Opposite
public import Mathlib.CategoryTheory.Preadditive.Transfer
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Preadditive structures and opposite categories

The forward opposite constructions are coherent instances.  Constructions recovering structure
on `C` from structure on `Cᵒᵖ` are explicit definitions, since registering both directions would
create typeclass-search cycles.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Preadditive

open CategoryTheory.Limits

variable (C : Type u) [Category.{v} C]

/-- Recover the preadditive structure on `C` explicitly from one on `Cᵒᵖ`.  This is deliberately
not an instance, to avoid a cycle with `instPreadditiveOpposite`. -/
@[stacks 010A, implicit_reducible]
noncomputable def ofOpposite [Preadditive Cᵒᵖ] : Preadditive C :=
  @Preadditive.ofFullyFaithful C _ Cᵒᵖᵒᵖ _
    (CategoryTheory.instPreadditiveOpposite Cᵒᵖ) (opOp C)
    (Functor.FullyFaithful.ofFullyFaithful (opOp C))

end CategoryTheory.Preadditive
