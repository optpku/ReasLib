/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.IsConnected
import Mathlib.Tactic.CrossRefAttribute

/-!
# Zigzags under bicategorical composition

Whiskering and horizontal composition preserve zigzag-connectedness in hom-categories.
-/

@[expose] public section

universe w v u

namespace CategoryTheory.Bicategory.Zigzag

open scoped Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

end CategoryTheory.Bicategory.Zigzag
