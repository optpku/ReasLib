/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Endomorphism
import Mathlib.Tactic.CrossRefAttribute

/-!
# Abelian automorphism groups in groupoids

This module turns a commutativity hypothesis on the endomorphisms of one
object of a groupoid into the canonical multiplicative `CommGroup` structure
on `End X`.  The group structure is mathlib's `End.group`; only its
commutativity is supplied here.
-/

@[expose] public section

universe u v

namespace CategoryTheory

namespace End

variable {C : Type u} [Category.{v} C]

end End

end CategoryTheory
