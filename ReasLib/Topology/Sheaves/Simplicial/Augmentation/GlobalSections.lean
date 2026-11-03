/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Composition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.Below.Naturality
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.RightDerived.Canonical
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived.Homotopy.Naturality
public import ReasLib.CategoryTheory.Functor.Derived.Composition.Right
public import ReasLib.CategoryTheory.Sites.GlobalSections.Additive
public import ReasLib.Topology.Sheaves.Simplicial.Augmentation.Derived
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Restriction

/-!
# Derived global-sections comparison for a Zariski augmentation

For an augmentation `a : Y ⟶ constSpace X`, inverse image of constant abelian
sheaves is constant, so `a_* ⋙ Γ(X, -) ≅ Γ(Y_Zar, -)` by uniqueness of right
adjoints. This Leray identification transports to `D⁺`, and the canonical
comparison `RΓ(X, -) ⟶ a⁻¹ ⋙ RΓ(Y_Zar, -)` is the derived unit of `a⁻¹ ⊣ Ra_*`
followed by that identification.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits TopCat TopologicalSpace

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject

variable {Y : SimplicialObject TopCat.{u}} {X : TopCat.{u}} (a : Y ⟶ constSpace X)

variable [HasSheafify (zariskiTopology Y) AddCommGrpCat.{u}]
variable [HasSheafify (zariskiTopology (constSpace X)) AddCommGrpCat.{u}]
variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [HasGlobalSectionsFunctor (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
variable [HasGlobalSectionsFunctor (zariskiTopology Y) AddCommGrpCat.{u}]

end CategoryTheory.SimplicialObject

end
