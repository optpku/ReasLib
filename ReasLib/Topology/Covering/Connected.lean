module

/-
Authors: Ze Yuan, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@4885723414c12d37f87f501b8d8b3115b62742f8:README.md (formalization Contributors column).
-/

public import ReasLib.Topology.Covering.PathConnected
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.Topology.Category.TopCat.Basic

@[expose] public section

universe u

open CategoryTheory

variable {B : Type u} [TopologicalSpace B]

/-- The category of connected covering spaces over `B`, realized as the full subcategory of the
over-category `Over (TopCat.of B)` on path-connected covering maps with path-connected total
space. -/
abbrev ConnectedCoveringSpace (B : Type u) [TopologicalSpace B] : Type (u + 1) :=
  ObjectProperty.FullSubcategory
    (fun X : Over (TopCat.of B) ↦
      IsPathConnectedCoveringMap X.hom ∧ PathConnectedSpace X.left)

namespace ConnectedCoveringSpace

/-- The underlying map of an object of `Cov(B)` is a path-connected covering
map over `B`. -/
theorem isPathConnectedCoveringMap (X : ConnectedCoveringSpace B) :
    IsPathConnectedCoveringMap X.obj.hom :=
  X.2.1

/-- The total space of an object of `Cov(B)` is path connected. -/
instance instPathConnectedSpace (X : ConnectedCoveringSpace B) : PathConnectedSpace X.obj.left :=
  X.2.2

/-- The total space of an object of `Cov(B)` is path connected. -/
theorem pathConnectedSpace (X : ConnectedCoveringSpace B) :
    PathConnectedSpace X.obj.left :=
  inferInstance

end ConnectedCoveringSpace
