/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.ExactSequence
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.MayerVietoris.Pushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.GlobalSections.Abelian

/-!
# Mayer–Vietoris triangle of abelian-valued derived global sections

An elementary distinguished square `(j : U ⟶ X, f : V ⟶ X)` determines a triangle
in `D(Ab.{u})` whose vertices are `RΓ(X, E)`, `RΓ(U, E|_U) ⊞ RΓ(V, E|_V)`, and
`RΓ(U ×_X V, E|_{U ×_X V})`, obtained by applying abelian-valued `RΓ(X, -)` to the
étale-pushforward triangle and conjugating by the Leray isomorphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules CategoryTheory.Limits
open CategoryTheory.Functor CategoryTheory.Pretriangulated
open CategoryTheory.ComposableArrows ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {U V X : AlgebraicSpace S}
variable (j : U ⟶ X) [Etale j] (f : V ⟶ X) [Etale f]

end AlgebraicGeometry.AlgebraicSpace.Modules
