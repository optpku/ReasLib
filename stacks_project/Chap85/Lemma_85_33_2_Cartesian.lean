/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.RingedSite
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Sheafification
public import stacks_project.Chap66.Lemma_66_18_8_Topos
public import stacks_project.Chap85.Lemma_85_33_1_Etale

/-!
# Cartesian sheaves on the spaces-étale total site

A sheaf on `spacesEtaleTotalTopology U` is cartesian when every simplex-operator
comparison `F(φ) : f_φ⁻¹ F_m ⟶ F_n` is an isomorphism.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Functor
open scoped Simplicial

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}} (U : SimplicialObject (AlgebraicSpace S))

variable (A : Type (u + 2)) [Category.{u + 1} A]

variable {X : AlgebraicSpace S} (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
