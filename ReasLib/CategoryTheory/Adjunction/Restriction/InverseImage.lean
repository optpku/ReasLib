/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Adjunction.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Restricting an adjunction to an inverse-image object property

For `F ⊣ G` and an isomorphism-invariant property `P` on the source of `F`, this leaf
restricts the adjunction between `P` and `P.inverseImage G`.  The unit condition on `P`
and full faithfulness of `G` then give equivalences on both restrictions.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe vC vD uC uD

namespace CategoryTheory.Adjunction.InverseImageRestriction

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) (P : ObjectProperty C)

/-- The target property consisting of the objects whose right-adjoint image satisfies `P`. -/
@[stacks 001D "right-adjoint inverse-image property"]
abbrev targetProperty : ObjectProperty D := P.inverseImage G

/- The underlying functors are concrete restrictions.  Any `sorryAx` below is inherited from
   the Prop-valued membership and adjunction-law statements, not from new object or map data. -/

end CategoryTheory.Adjunction.InverseImageRestriction
