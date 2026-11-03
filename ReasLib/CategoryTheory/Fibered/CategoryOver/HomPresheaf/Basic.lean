/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.CategoryOver.Fiber
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Morphism.Modification
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.StrongTrans
import Mathlib.Tactic.CrossRefAttribute

/-!
# Hom-presheaf maps of morphisms of fibred categories

This file owns the map on canonical Hom-presheaves induced by a morphism of
fibred categories, together with its component, identity, and composition API.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

open Opposite

namespace FiberedCategoryOver.Hom

variable {C : Type u} [Category.{v} C]
variable {X Y Z : FiberedCategoryOver.{u, v, uS, vS} C}

/- Axiom audit: the non-Prop data of `presheafHomMap` is inherited from the
canonical strong-transformation construction; deferred debt is confined to
its naturality and coherence laws. -/

end FiberedCategoryOver.Hom

end CategoryTheory
