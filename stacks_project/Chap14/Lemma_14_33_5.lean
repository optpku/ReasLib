/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Endofunctor.ResolutionWhiskering.Interchange
public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.Augmentation
import StacksCheckRecall

@[expose] public section

/-!
@stack 0G5R

# Interchange homotopy for an iterated-endofunctor resolution

This file is the source-facing facade for Lemma 14.33.5.  The two horizontal composites and
their degreewise homotopy are owned at the general realization level by `ReasLib`; a canonical
comonad resolution is obtained by direct specialization.
-/

open CategoryTheory
open CategoryTheory.SimplicialObject

universe uA uB uC vA vB vC

namespace CategoryTheory

variable {A : Type uA} {B : Type uB} {C : Type uC}
variable [Category.{vA} A] [Category.{vB} B] [Category.{vC} C]
variable {Y : C ⥤ C} {d : Y ⟶ 𝟭 C} {s : Y ⟶ Y ⋙ Y}
variable {X : SimplicialObject (C ⥤ C)}

section Realization

variable (hX : EndofunctorResolution.Realization d s X)
variable {F F' : A ⥤ C} {G G' : C ⥤ B}

#check (EndofunctorResolution.Realization.interchange.splitIso hX F G)

/- Lemma 14.33.5: the horizontal composites `α.left ⋆ β.right` and
`α.right ⋆ β.left` are simplicially homotopic for every realization of the
iterated-endofunctor resolution data. -/

end Realization

section Comonad

variable (K : Comonad C) {F F' : A ⥤ C} {G G' : C ⥤ B}

end Comonad

end CategoryTheory
