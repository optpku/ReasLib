/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphisms of costructured arrows

This file gives the reusable Hom API for `CostructuredArrow`, dual to the corresponding
`StructuredArrow` API. A morphism is identified with its left component together with the
defining triangle. When the target structure map is an isomorphism, a second interface rewrites
the triangle using its inverse.
-/

@[expose] public section

universe uC vC uD vD

namespace CategoryTheory.CostructuredArrow

variable {C : Type uC} [Category.{vC} C]
variable {D : Type uD} [Category.{vD} D]
variable {S : C ⥤ D} {T : D}

noncomputable section

end

end CategoryTheory.CostructuredArrow

/- Axiom audit: `homEquiv`, `homMkInv`, and `homEquivInv` retain their supplied left-component
maps as explicit non-Prop data. Any statement-stage `sorryAx` reported below is confined to the
Prop-valued triangle and inverse-law fields. -/
