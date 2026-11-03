/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Restriction
public import stacks_project.Chap75.Lemma_75_11_3_GlobalSections
public import stacks_project.Chap75.Lemma_75_8_4_Linear
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.GlobalSections.OverAffine

/-!
# Derived global sections over an affine base

For an algebraic space `X` over a ring `A`, derived global sections `RΓ(X, -)`
land in `D(Γ(X, 𝒪_X))`. Restricting scalars along the structure map
`A →+* Γ(X, 𝒪_X)` yields the functor `RΓ(X, -) : D(𝒪_X) ⥤ D(A)`.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

/- Derived global sections over an affine base. -/

/- The defining functor equation for derived global sections over an affine base. -/

/- The object equation for derived global sections over an affine base. -/

end AlgebraicGeometry.AlgebraicSpace.Modules
