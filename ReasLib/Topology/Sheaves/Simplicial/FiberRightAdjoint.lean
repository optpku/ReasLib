/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.Topology.Category.TopCat.DiagramOpens.Component

/-!
# Right extension from one degree of the diagram-open site

At `(i,U)` the right extension is the product over arrows `n ⟶ i` of
sections on the inverse image of `U`. Covers have fixed degree, so each
factor satisfies the ordinary open-cover sheaf condition.
-/
@[expose] public section
open CategoryTheory TopologicalSpace TopCat Opposite
noncomputable section
universe u
namespace CategoryTheory.SimplicialObject

/-- Inverse image of a diagram open along a fixed base arrow. -/
def fiberOpen (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (U : DiagramOpens X) (a : n ⟶ U.base) : Opens (X.obj n) :=
  (Opens.map (X.map a)).obj U.opens

/-- The canonical arrow from an inverse-image open to its diagram open. -/
def fiberOpenLift (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (U : DiagramOpens X) (a : n ⟶ U.base) :
    (DiagramOpens.fiber X n).obj (fiberOpen X n U a) ⟶ U :=
  DiagramOpens.homMk a (fun _ h => h)

/-- An arrow of diagram opens induces the corresponding containment of inverse images. -/
theorem fiberOpen_le (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    {U V : DiagramOpens X} (g : U ⟶ V) (a : n ⟶ U.base) :
    fiberOpen X n U a ≤ fiberOpen X n V (a ≫ g.base) := by
  intro x hx
  change (X.map (a ≫ g.base)).hom x ∈ V.opens
  rw [X.map_comp]
  exact g.mapsTo hx

/-- The product of sections indexed by arrows from a fixed degree. -/
def fiberRightSections (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (G : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u))
    (U : (zariskiSite X)ᵒᵖ) : Type u :=
  (arrow : n ⟶ U.unop.base) → G.obj.obj (op (fiberOpen X n U.unop arrow))

/-- Restriction of indexed sections along a diagram-open arrow. -/
def fiberRightSectionsMap (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (G : Sheaf (Opens.grothendieckTopology (X.obj n)) (Type u))
    {U V : (zariskiSite X)ᵒᵖ} (morphism : U ⟶ V) :
    fiberRightSections X n G U ⟶ fiberRightSections X n G V :=
  TypeCat.ofHom fun sections arrow =>
    G.obj.map (homOfLE (fiberOpen_le X n morphism.unop arrow)).op
      (sections (arrow ≫ morphism.unop.base))

/-- The identity-stage inverse-image open agrees with the original open. -/
theorem fiberOpen_id (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)
    (U : Opens (X.obj n)) :
    fiberOpen X n ((DiagramOpens.fiber X n).obj U) (𝟙 n) = U := by
  change (Opens.map (X.map (𝟙 n))).obj U = U
  rw [X.map_id, Opens.map_id_obj]

variable (X : SimplicialObject TopCat.{u}) (n : SimplexCategoryᵒᵖ)

end CategoryTheory.SimplicialObject
