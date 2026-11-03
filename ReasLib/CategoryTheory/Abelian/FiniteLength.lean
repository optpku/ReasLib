/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.CategoryTheory.Noetherian
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Finite-Length Objects in Abelian Categories

This file packages the Artinian and Noetherian conditions as the object property
`isFiniteLengthObject`.  It also supplies the missing Serre-class instances and the corresponding
short-exact-sequence API.
-/

@[expose] public section

open Opposite

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- The object property of being both Artinian and Noetherian. -/
def isFiniteLengthObject : ObjectProperty C :=
  isArtinianObject ⊓ isNoetherianObject

/-- An object has finite length when it is both Artinian and Noetherian. -/
abbrev IsFiniteLengthObject (X : C) : Prop :=
  isFiniteLengthObject.Is X

namespace ShortComplex

variable [Abelian C] {S : ShortComplex C}

end ShortComplex

end CategoryTheory
