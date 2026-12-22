/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.SimplicialScheme.Zariski
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.PullbackMixedUniverse
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.Topology.Category.TopCat.DiagramOpens.Component
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous.Colimits
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.ConcreteSheafification
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Local presentation construction for simplex restriction

This leaf deliberately does not import `Module.Component`. All local presentations
come from the one supplied total-site presentation. The generator image is evaluated on
the source chart and sent through the existing scheme pullback adjunction unit; its
extension to the target chart is the cokernel descent of the restricted presentation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TopCat TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.SimplicialObject.StagePresentation

variable (U : SimplicialObject Scheme.{u})

-- `Presentation` carries the sheafification assumptions of its actual slice site in
-- its type. Keep these providers local and tied to the exact total/stage slice
-- heads before elaborating later declaration types; native checking is still required.
local instance totalSliceWeakSheafify
    (X : DiagramOpens (forgetToTop.obj U)) :
    HasWeakSheafify
      ((CategoryTheory.SimplicialObject.zariskiTopology (forgetToTop.obj U)).over X)
      AddCommGrpCat.{u} :=
  (CategoryTheory.plusPlusAdjunction
    ((CategoryTheory.SimplicialObject.zariskiTopology (forgetToTop.obj U)).over X)
    AddCommGrpCat.{u}).isRightAdjoint

local instance stageSliceWeakSheafify (n : SimplexCategoryᵒᵖ)
    (W : Opens ((forgetToTop.obj U).obj n)) :
    HasWeakSheafify ((Opens.grothendieckTopology ((forgetToTop.obj U).obj n)).over W)
      AddCommGrpCat.{u} :=
  (CategoryTheory.plusPlusAdjunction
    ((Opens.grothendieckTopology ((forgetToTop.obj U).obj n)).over W)
    AddCommGrpCat.{u}).isRightAdjoint

/-- The actual total-slice functor associated with an arrow from a stage open. -/
def sliceFunctor {n : SimplexCategoryᵒᵖ}
    {X : DiagramOpens (forgetToTop.obj U)}
    {W : Opens ((forgetToTop.obj U).obj n)}
    (a : DiagramOpens.ofOpens (forgetToTop.obj U) n W ⟶ X) :
    Over W ⥤ Over X :=
  Over.post (X := W) (DiagramOpens.fiber (forgetToTop.obj U) n) ⋙ Over.map a

variable {n m : SimplexCategory} (φ : n ⟶ m) 

end AlgebraicGeometry.SimplicialObject.StagePresentation
