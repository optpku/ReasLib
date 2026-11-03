/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Separation
public import ReasLib.CategoryTheory.Fibered.Groupoids.BaseProjection.Naturality
public import ReasLib.CategoryTheory.Fibered.Groupoids.Product
public import ReasLib.CategoryTheory.Fibered.Groupoids.Diagonal.Construction
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.Postcompose
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Modification.Iso.Construction
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Functoriality.Coherence.Composition
public import ReasLib.CategoryTheory.Fibered.TwoFibreProduct.FullSubbicategory.Functoriality.Map.Functor

/-!
# Isom comparison along a morphism of algebraic stacks

For maps `x1, x2 : T ⟶ X`, the Isom object is the two-fibre product of the
diagonal of `T` against `T ×_X T ⟶ T ×_S T`. Postcomposition induces a
comparison between these Isom objects. Separation properties of the
postcomposing morphism control the properties of this comparison.
-/

@[expose] public section

-- Public constructions unfold through private componentwise isomorphism assemblies.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory AlgebraicGeometry
open Bicategory
open FiberedCategoryOver.Groupoids
open scoped Bicategory
open scoped CategoryTheory.Bicategory.CospanTransform

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack

end AlgebraicGeometry.AlgebraicStack
