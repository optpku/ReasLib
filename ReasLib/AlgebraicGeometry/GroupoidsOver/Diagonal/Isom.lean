/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Reindex.NatIso
public import ReasLib.CategoryTheory.Fibered.ChosenCleavage.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.Fiber
public import ReasLib.CategoryTheory.Fibered.HomPresheaf.Isom
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.Isom
public import ReasLib.CategoryTheory.Sites.Descent.HomPresheaf.StrongTrans
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic

/-!
# Isomorphism-presheaf maps along morphisms of groupoid fibrations

A 1-morphism `f : X ⟶ Y` of categories fibred in groupoids induces
`Isom_X(x, x') ⟶ Isom_Y(f(x), f(x'))`. A fibrewise isomorphism
`α : f(x) ≅ f(x')` transposes to a section of the target over `T`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite Functor
open FiberedCategoryOver.Groupoids
open scoped Bicategory CategoryTheory

noncomputable section

universe u

namespace CategoryTheory.FiberedCategoryOver.Groupoids.Hom.diagonal

variable {S : Scheme.{u}} {X Y : GroupoidsOver S}

end CategoryTheory.FiberedCategoryOver.Groupoids.Hom.diagonal
