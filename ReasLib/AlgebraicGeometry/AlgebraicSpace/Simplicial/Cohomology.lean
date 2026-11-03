/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Simplicial.GlobalSections

/-!
# Spaces-étale cohomology, stage pullback, and first-page targets

Bounded-below étale cohomology of an abelian sheaf on an algebraic space is
`H^n_étale(Y, -)`, realized as homology of `RΓ(Y_étale, -)` after placing the
sheaf in `D⁺`. For an augmentation `a : U ⟶ X`, the sheaf `F_n` is the
spaces-étale pullback of `F` along `a.app (op ⦋n⦌)`, and the first-page target
of the ph-hypercovering spectral sequence is `H^q_étale(U_p, F_p)`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace.Simplicial
open Functor DerivedCategory ZeroObject
open scoped Simplicial

noncomputable section

namespace AlgebraicGeometry.AlgebraicSpace.Simplicial

variable {S : Scheme.{u}}

variable {X : AlgebraicSpace S} {U : SimplicialObject (AlgebraicSpace S)}
variable (a : U ⟶ (const SimplexCategoryᵒᵖ).obj X)

end AlgebraicGeometry.AlgebraicSpace.Simplicial

end
