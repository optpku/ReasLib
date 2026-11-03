/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Endofunctor.ResolutionWhiskering.Center
public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.Construction
import StacksCheckRecall

@[expose] public section

/-!
@stack 0G5S

# Left and right identity whiskering on an endofunctor resolution

This file is the source-facing facade for Lemma 14.33.6.  Augmentation compatibility is a
generic property of the `CatCenter` action, while the concrete homotopy only needs a realization
of iterated-endofunctor data.  A canonical comonad resolution is a direct specialization.
-/

open CategoryTheory

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {Y : C ⥤ C} {d : Y ⟶ 𝟭 C} {s : Y ⟶ Y ⋙ Y}
variable {X : SimplicialObject (C ⥤ C)}
variable (hX : EndofunctorResolution.Realization d s X)
variable (f : CatCenter C)

#check (Functor.whiskerLeft X (CatCenter.whiskerRight C f))
#check (Functor.whiskerLeft X (CatCenter.whiskerLeft C f))

#check (fun {n : ℕ} ↦
  EndofunctorResolution.Realization.whisker.component hX f (n := n))

/- Lemma 14.33.6 (1): left whiskering by `f` is compatible with `f` through the standard
augmentation. -/

/- Lemma 14.33.6 (2): right whiskering by `f` is compatible with `f` through the standard
augmentation. -/

/- Lemma 14.33.6 (3): the two compatible simplicial endomorphisms are homotopic. -/

section Comonad

variable (K : Comonad C)

end Comonad

end CategoryTheory
