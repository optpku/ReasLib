/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheaf
public import ReasLib.CategoryTheory.Sites.Family.CoverLifting
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Directed.PresheafFiber

/-!
# Separation by directed refinements

This file owns separation of raw presheaf-fiber sections and the directed
refinement existence statements that preserve separation while adding
finite-cover lifts.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v w r q w'

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

namespace DirectedRefinement

variable {C : Type u} [Category.{v} C]
variable {ι : Type w} [Preorder ι] {S : ιᵒᵖ ⥤ C}

namespace Separates

namespace Target

end Target

end Separates

end DirectedRefinement

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
