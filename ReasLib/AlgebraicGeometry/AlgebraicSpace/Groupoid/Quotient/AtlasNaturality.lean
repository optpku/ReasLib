/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Cartesian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.AtlasSquare
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.IsoComma
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Associator
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Precomposition
public import ReasLib.CategoryTheory.Fibered.CartesianBasedFunctor.Postcomposition

/-!
# Naturality of quotient-stack atlases

A morphism of groupoids induces the naturality square of their quotient atlases. If its source
square is cartesian, this naturality square is a two-fibre product.
-/

@[expose] public section

-- Exposed isomorphism data use private coherence specializations rather than public wrappers.
set_option backward.privateInPublic true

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
