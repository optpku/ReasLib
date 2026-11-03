/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.MorphismProperty.Hypercovering
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.Sites.Simplicial.Cech
public import ReasLib.CategoryTheory.Sites.WeaklyContractible
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Descent along weakly contractible singleton hypercovers

A simplicial object over a site object is a singleton hypercover when its augmentation in
degree zero and all relative matching maps generate covering sieves. Degreewise weak
contractibility identifies its total Čech complex with bounded-below derived sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open DerivedCategory.Plus (Q)

noncomputable section

universe w v u

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

namespace Cech

end Cech

end CategoryTheory.SimplicialObject
