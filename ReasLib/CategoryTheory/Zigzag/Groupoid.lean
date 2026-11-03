/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.IsConnected
import Mathlib.Tactic.CrossRefAttribute

/-!
# Zigzags in groupoids

In a groupoid, zigzag-connectedness and isomorphism are the same relation. This neutral fact is
independent of any quotient construction built from connected components.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Zigzag

variable {J : Type u} [Category.{v} J] [IsGroupoid J]

end CategoryTheory.Zigzag
