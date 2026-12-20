/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.Topology.Category.TopCat.Basic
public import ReasLib.CategoryTheory.Sites.TopCat.Size

/-!
# Image-generated topological subsheaves and sheafification

A morphism from a presheaf of topological spaces to a sheaf factors through
the subsheaf of sections locally in its image, with induced topologies.
-/

@[expose] public section

universe u v

noncomputable section

open CategoryTheory Opposite

namespace CategoryTheory.Presheaf

variable {C : Type u} [Category.{v} C]

/-- The type-valued subpresheaf of sections of `G` that lie locally in the image of `φ`. -/
def imageGeneratedSubfunctor {J : GrothendieckTopology C}
    {F : Cᵒᵖ ⥤ TopCat.{max u v}} {G : Sheaf J TopCat.{max u v}}
    (φ : F ⟶ G.obj) : Subfunctor (G.obj ⋙ forget TopCat.{max u v}) :=
  (Subfunctor.range (Functor.whiskerRight φ (forget TopCat.{max u v}))).sheafify J

end CategoryTheory.Presheaf

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]

end CategoryTheory
