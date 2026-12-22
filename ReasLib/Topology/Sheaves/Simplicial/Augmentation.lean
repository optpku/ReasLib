/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
public import ReasLib.Topology.Category.TopCat.DiagramOpens.Constant
public import ReasLib.Topology.Sheaves.Simplicial.FiberRightAdjoint
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Augmentation morphisms of simplicial sheaf topoi

An augmentation induces a geometric morphism whose inverse image is degreewise
topological inverse image and whose direct image is a coface equalizer.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace TopCat
open scoped Simplicial CategoryTheory.MorphismOfTopoiIn

noncomputable section
universe u
namespace CategoryTheory.SimplicialObject

variable {Y : SimplicialObject TopCat.{u}} {X : TopCat.{u}} (a : Y ⟶ constSpace X)

/-- The continuous map from degree `n` of an augmented simplicial space to its target. -/
def componentSpaceMap (n : ℕ) : Y.obj (op ⦋n⦌) ⟶ X :=
  a.app (op ⦋n⦌)

/-- The degreewise map is the corresponding component of the augmentation. -/
theorem componentSpaceMap_app (n : ℕ) :
    componentSpaceMap a n = a.app (op ⦋n⦌) := rfl

namespace Augmentation

end Augmentation
end CategoryTheory.SimplicialObject
