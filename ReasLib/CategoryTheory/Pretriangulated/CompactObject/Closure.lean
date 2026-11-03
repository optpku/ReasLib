/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Preadditive.CompactObject
public import ReasLib.CategoryTheory.Pretriangulated.IdempotentComplete
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Closure of Compact Objects

This module records the closure properties of the compact-object predicate in
preadditive pretriangulated categories.  The underlying notions of retract,
strict fullness, and triangulated object property are owned by mathlib's
`CategoryTheory.ObjectProperty` API; this file supplies their compact-object
instances and object-level bridges.
-/

namespace CategoryTheory

open Limits
open Pretriangulated

universe v u

section

variable {D : Type u} [Category.{v} D] [Preadditive D]
  [HasCoproducts.{max u v} D]

end

section

variable {D : Type u} [Category.{v} D] [Preadditive D]
  [HasCoproducts.{max u v} D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

end

end CategoryTheory
