/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphisms of structured arrows

This file gives the reusable Hom API for `StructuredArrow`. A morphism is identified with its
right component together with the defining triangle, independently of any fibered-category
application. When the source structure map is an isomorphism, a second interface rewrites the
triangle using its inverse.
-/

@[expose] public section

universe uC vC uD vD

namespace CategoryTheory.StructuredArrow

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {S : D} {T : C ⥤ D}

noncomputable section

end

end CategoryTheory.StructuredArrow
