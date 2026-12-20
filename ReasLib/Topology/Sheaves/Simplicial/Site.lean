/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Category.TopCat.DiagramOpens.Site
public import Mathlib.Topology.Sheaves.Sheaf

/-!
# Restriction to stages of a simplicial Zariski site

The Zariski site and its topology are owned by `TopCat.DiagramOpens`. This leaf supplies the
inverse-image-open arrows and restrictions of sheaves needed to describe a sheaf as a system
on the stages of the simplicial space.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace TopCat

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialObject

variable (X : SimplicialObject TopCat.{u})

/-- The arrow from an inverse-image open to the original open, over its given stage map. -/
def pullbackHom {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (V : Opens (X.obj m)) :
    DiagramOpens.ofOpens X n ((Opens.map (X.map f)).obj V) ⟶
      DiagramOpens.ofOpens X m V :=
  DiagramOpens.homMk f (fun _ hx ↦ hx)

/-- The stage map of the inverse-image-open arrow is the supplied map. -/
@[simp] theorem pullbackHom_base {n m : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) (V : Opens (X.obj m)) : (pullbackHom X f V).base = f := rfl

variable (C : Type v) [Category.{w} C]

end CategoryTheory.SimplicialObject
