/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Sites.Family.CoverLifting
public import ReasLib.CategoryTheory.Sites.Point.OrderedRefinement.Basic
public import ReasLib.CategoryTheory.Sites.Point.EssentiallySmallFiber.Basic
public import ReasLib.CategoryTheory.Sites.Point.Reindexing.Fiber
public import ReasLib.CategoryTheory.Sites.Point.Reindexing.OrderEmbedding.Basic

/-!
# Finite-cover requests along refinements

This module owns finite-cover lifting requests for essentially-small inverse
systems and their transport and solution API along ordered refinements.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u v w r r' q

noncomputable section

namespace CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered

/- The finite-cover lifting requests attached to the object fiber of an
essentially-small inverse system. This is the reusable request owner; it does
not require directedness of the index. -/
namespace EssentiallySmallFiber

variable {C : Type u} [Category.{v} C]
variable {I : Type w} [Category.{r} I]
variable [LocallySmall.{q} C] [EssentiallySmall.{q} Iᵒᵖ]

/- The finite-cover request API specialized to object fibers of essentially-small inverse
systems. -/
namespace CoverLift

/-- A finite-cover lifting request for the object fiber of an essentially-small inverse
system. -/
noncomputable abbrev Request
    (J : GrothendieckTopology C) (S : Iᵒᵖ ⥤ C) : Type (max u v q) :=
  Functor.CoverLift.Request J (EssentiallySmallFiber.fiber S)

end CoverLift
end EssentiallySmallFiber

namespace OrderedRefinement

variable {C : Type u} [Category.{v} C]
variable {ι : Type w} [Preorder ι]
variable {ι' : Type r} [Preorder ι']
variable {S : ιᵒᵖ ⥤ C} {T : ι'ᵒᵖ ⥤ C}
variable {J : GrothendieckTopology C}
variable [LocallySmall.{q} C]
variable [EssentiallySmall.{q} ιᵒᵖ] [EssentiallySmall.{q} ι'ᵒᵖ]

section Composition

variable {ι'' : Type r'} [Preorder ι'']
variable {U : ι''ᵒᵖ ⥤ C}
variable [EssentiallySmall.{q} ι''ᵒᵖ]

end Composition

end OrderedRefinement

end CategoryTheory.GrothendieckTopology.Point.ofIsCofiltered
