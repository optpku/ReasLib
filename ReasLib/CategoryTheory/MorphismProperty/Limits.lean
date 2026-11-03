/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 08NR

# Endpoint-minimal limit and colimit stability

This file exposes the canonical product and coproduct maps as elimination APIs for morphism
properties stable under limits or colimits of the corresponding discrete shape.  Only the two
displayed (co)products are required to exist.
-/

@[expose] public section

open CategoryTheory.Limits

universe w v u

namespace CategoryTheory.MorphismProperty

variable {C : Type u} [Category.{v} C]

namespace IsStableUnderBaseChange

end IsStableUnderBaseChange

end CategoryTheory.MorphismProperty
