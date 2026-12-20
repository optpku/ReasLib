/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Topology.Category.TopCat.DiagramOpens.Component

/-!
# Degree-forgetting projection of a constant simplicial Zariski site

For a topological space `X` viewed as a constant simplicial space, the forget-degree
functor `U ↦ U` from `X_{•,Zar}` to `X_Zar`, together with the associated cosimplicial
assembly of degreewise restrictions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace TopCat
open scoped Simplicial

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject

/-- The constant simplicial topological space with value `X`. -/
abbrev constSpace (X : TopCat.{u}) : SimplicialObject TopCat.{u} :=
  (const TopCat.{u}).obj X

/-- The constant simplicial space evaluates to `X` in every degree. -/
theorem constSpace_obj (X : TopCat.{u}) (n : SimplexCategoryᵒᵖ) :
    (constSpace X).obj n = X :=
  rfl

end CategoryTheory.SimplicialObject
