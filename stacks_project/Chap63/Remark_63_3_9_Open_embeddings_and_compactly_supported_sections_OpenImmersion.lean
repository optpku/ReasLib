/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import Mathlib.CategoryTheory.Sites.Continuous
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import stacks_project.Chap59.Definition_59_70_1_ExtensionByZero
public import stacks_project.Chap63.Definition_63_3_7_CompactSupport
public import stacks_project.Chap63.Remark_63_3_5_Covariance_with_respect_to_open_embeddings_OpenImmersion

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.CompactSupport.OpenImmersion

@[expose] public section

open CategoryTheory Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Etale

noncomputable section

universe u

#check (AlgebraicGeometry.Scheme.Etale.globalEtaleOpenImmersion :
  ∀ {k : Type u} [Field k] {X X' : SchemeOverField k} (j : X' ⟶ X)
    [IsOpenImmersion j.left],
    (etaleRestriction j.left).obj (globalEtale X'.left) ⟶ globalEtale X.left)

end
