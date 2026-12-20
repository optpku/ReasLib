/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Limits.HasLimits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphisms between Explicit Colimit Cocones

This leaf gives the bundled `ColimitCocone` interface to Mathlib's universal-property maps.
It applies to arbitrary diagram shapes and keeps the chosen colimit cocones explicit, without
requiring `HasColimit` instances or replacing them by globally selected colimits.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v v' u u'

namespace CategoryTheory.Limits.ColimitCocone

variable {J : Type u} [Category.{v} J]
variable {C : Type u'} [Category.{v'} C]

/-- The map between two explicit colimit cocone points induced by a natural transformation.

This is the bundled `ColimitCocone` interface to `IsColimit.map`. -/
@[stacks 002F "explicit colimit cocone map"]
def map {F G : J ⥤ C} (P : ColimitCocone F) (Q : ColimitCocone G) (f : F ⟶ G) :
    P.cocone.pt ⟶ Q.cocone.pt :=
  P.isColimit.map Q.cocone f

end CategoryTheory.Limits.ColimitCocone
