/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Morphism.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.AffineTensorPullback

/-!
# 2-arrows from isomorphisms of affine tensor functors

If `X` is an algebraic stack with affine diagonal, then an isomorphism of the
tensor functors `fᵢ* : QCoh(O_X) ⥤ ModuleCat B` attached to two morphisms
`fᵢ : Spec(B) ⟶ X` is induced by a 2-arrow `f₁ ⟶ f₂`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open FiberedCategoryOver.Groupoids
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.QCoh

end AlgebraicGeometry.GroupoidsOver.QCoh

