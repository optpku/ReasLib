/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaves.Simplicial.FiberRightAdjoint
public import ReasLib.Topology.Category.TopCat.DiagramOpens.SimplicialMap
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Topology.Sheaves.Functors

/-!
# Degreewise direct and inverse image of simplicial sheaves

Restriction to a degree commutes with direct image and canonically with inverse image
along the corresponding component map of a morphism of simplicial spaces.
-/

@[expose] public section
open CategoryTheory Functor TopologicalSpace TopCat Opposite
noncomputable section
universe u
namespace CategoryTheory.SimplicialObject
variable {X Y : SimplicialObject TopCat.{u}}

variable (f : Y ⟶ X) (n : SimplexCategoryᵒᵖ)

variable [HasWeakSheafify (zariskiTopology Y) (Type u)]
variable [HasWeakSheafify (Opens.grothendieckTopology (Y.obj n)) (Type u)]

variable [∀ P : (Opens (X.obj n))ᵒᵖ ⥤ Type u, (Opens.map (f.app n)).op.HasLeftKanExtension P]

end CategoryTheory.SimplicialObject
