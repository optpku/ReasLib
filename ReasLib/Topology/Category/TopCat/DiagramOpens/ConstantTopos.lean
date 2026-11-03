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

/-!
# The morphism of topoi from a constant simplicial space

For a topological space `X` viewed as a constant simplicial space, the degree-forgetting
functor `U ↦ U` from `X_{•,Zar}` to `X_Zar` is continuous and cocontinuous, and induces a
morphism of topoi `g : Sh(X_{•,Zar}) ⟶ Sh(X)` together with a left adjoint `g_!` of `g⁻¹`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits Opposite TopologicalSpace TopCat
open scoped Simplicial CategoryTheory.MorphismOfTopoiIn

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject

variable (X : TopCat.{u})

section MorphismOfTopoi

variable [HasSheafify (zariskiTopology (constSpace X)) (Type u)]

section LowerShriek

variable [HasWeakSheafify (Opens.grothendieckTopology X) (Type u)]

end LowerShriek

end MorphismOfTopoi

end CategoryTheory.SimplicialObject
