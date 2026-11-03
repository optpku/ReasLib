/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Augmentation
import StacksCheckRecall

/-!
@stack 018H

# Lemma 14.20.2 compatibility facade

The generic classification of augmentations by a compatible zero-simplex is owned by
`ReasLib.AlgebraicTopology.SimplicialObject.Augmentation`. This module retains the historical
Chapter 14 import path and source traceability.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u v

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C]
variable (U : SimplicialObject C) (X : C)
variable (alpha : U ⟶ (const C).obj X) (e : Augmentation.Compatible U X)
variable {V : SimplicialObject C} {Y : C} (f : V ⟶ U) (g : X ⟶ Y)

/- Lemma 14.20.2: augmentations are classified by compatible degree-zero maps. -/

/- Companion computation: the forward classifier is evaluation in degree zero. -/

/- Companion computation: reconstruction has the prescribed degree-zero component. -/

end CategoryTheory.SimplicialObject
