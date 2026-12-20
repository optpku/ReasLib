/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.EqualizerSheafCondition

/-!
# The restriction fork for a family of arrows

For a type-valued presheaf and a family of arrows into a common object, the pairwise
pullbacks give two maps from families of sections to families of sections on the overlaps.
Restricting a section on the common object gives a family whose two restrictions to each
overlap agree. This module packages that restriction map and the agreement equation as a
fork over the two maps in the equalizer sheaf condition.
-/

@[expose] public section

noncomputable section

universe t w v u

namespace CategoryTheory.Equalizer.Presieve.Arrows

open CategoryTheory.Limits Opposite

variable {C : Type u} [Category.{v} C]
variable (P : Cᵒᵖ ⥤ Type w)
variable {B : C} {I : Type t} [Small.{w} I]
variable (X : I → C) (π : (i : I) → X i ⟶ B)
variable [(Presieve.ofArrows X π).HasPairwisePullbacks]

/-- The restriction fork associated with an indexed family of arrows into a common object. -/
def fork : Fork (firstMap P X π) (secondMap P X π) :=
  Fork.ofι (forkMap P X π) (w P X π)

end CategoryTheory.Equalizer.Presieve.Arrows
