/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Monoidal.Adjunction.ProjectionFormula
public import ReasLib.CategoryTheory.Monoidal.Bimod.ChangeOfScalars
import Mathlib.Tactic.CrossRefAttribute

/-!
# Module categories induced by a monoidal adjunction

A monoidal right adjoint transports modules over a monoid object.  When the adjunction satisfies
the projection formula, its left adjoint transports those modules back: the target action is the
projection-formula isomorphism followed by the image of the source action.  This file constructs
that left adjoint explicitly and lifts the ambient adjunction to right-module categories.
-/

@[expose] public section

open CategoryTheory.MonoidalCategory

noncomputable section

universe uC vC uD vD

namespace CategoryTheory.Adjunction

variable {C : Type uC} [Category.{vC} C] [MonoidalCategory C]
variable {D : Type uD} [Category.{vD} D] [MonoidalCategory D]
variable {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
variable [R.LaxMonoidal] [L.OplaxMonoidal] [adj.IsMonoidal]
variable [adj.ProjectionFormulaMap]

namespace RightModuleLowerShriek

variable (A : Mon D)

/-- The right action on the lower shriek of an `R(A)`-module. -/
@[stacks 0FRA "projection-formula action on module lower shriek"]
noncomputable def actRight (M : Bimod.RightModule (R.mapMon.obj A)) :
    L.obj M.X ⊗ A.X ⟶ L.obj M.X :=
  (adj.projectionFormulaMapIso M.X A.X).hom ≫ L.map M.actRight

end RightModuleLowerShriek

end CategoryTheory.Adjunction

end
