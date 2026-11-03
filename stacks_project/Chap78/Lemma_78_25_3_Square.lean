/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Postcomposition
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Precomposition
public import stacks_project.Chap78.Lemma_78_22_2_Square
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.AtlasNaturality

/-!
# Atlas square of a morphism of groupoids in algebraic spaces

A morphism `f : Hom G H` determines cartesian functors `π : 𝒮_U ⟶ [U/R]`,
`𝒮(f.obj) : 𝒮_U ⟶ 𝒮_{U'}`, `[f] : [U/R] ⟶ [U'/R']`, and `π' : 𝒮_{U'} ⟶ [U'/R']`
over `(Sch/S)_fppf`. After aligning Hom-universes, these form a cone on the same
cospan `([f], π')` as `isoCommaCone`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.GroupoidAlgebraicSpace CategoryTheory.Limits Opposite
open CategoryTheory.Bicategory CategoryTheory.Functor
open Functor.IsFibered.InGroupoids.Stackification
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace.Hom

variable {S : Scheme.{u}} {B : AlgebraicSpace S} {G H : GroupoidAlgebraicSpace B}

end AlgebraicGeometry.GroupoidAlgebraicSpace.Hom
