/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Point.Refinement.Directed.Hom
public import ReasLib.CategoryTheory.Sites.Point.Refinement.Request

/-!
# Finite-cover requests along directed refinements

This file owns request transport and solution predicates for fixed-endpoint
refinement morphisms and directed refinements.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v w r r' r'' q

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

namespace DirectedInverseSystem

variable {C : Type u} [Category.{v} C]
variable {X : DirectedInverseSystem.{u, v, r, q} C}
variable {Y : DirectedInverseSystem.{u, v, r', q} C}
variable {Z : DirectedInverseSystem.{u, v, r'', q} C}
variable {J : GrothendieckTopology C}

namespace RefinementHom

end RefinementHom

end DirectedInverseSystem

namespace DirectedRefinement

variable {C : Type u} [Category.{v} C]
variable {ι : Type w} [Preorder ι] {S : ιᵒᵖ ⥤ C}
variable {J : GrothendieckTopology C}

/-- A finite-cover request attached to the source fiber owned by a directed refinement. -/
noncomputable abbrev Request [LocallySmall.{q} C]
    (R : DirectedRefinement.{u, v, w, r, q} S) (J : GrothendieckTopology C) :=
  Functor.CoverLift.Request J R.sourceFiber

end DirectedRefinement

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
