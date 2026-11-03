/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.ObjectProperty.ColimitsClosure
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.Order.Directed
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.ObjectProperty.FiniteCoproductClosure

@[expose] public section

/-!
# Suprema of Object-Property Closures

This leaf records the generic interchange between directed or monotone unions
and colimit, finite-coproduct, or retract closure.
-/

open CategoryTheory
open CategoryTheory.Limits

universe v u

namespace CategoryTheory.ObjectProperty

section

variable {C : Type u} [Category.{v} C]

end

end CategoryTheory.ObjectProperty
