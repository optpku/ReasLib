/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Map.Absolute.Construction
public import ReasLib.CategoryTheory.Fibered.Stack.Inertia.Groupoids.AbsoluteMaps
public import ReasLib.CategoryTheory.Inertia.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.AtlasNaturality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Inertia.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Inertia.Presentation

/-!
# Stabilizer square of a quotient stack

A groupoid in algebraic spaces determines a morphism of groupoids from the inertia
presentation `(G, R')` to `(U, R)`, cartesian functors `𝒮_G ⟶ I_{[U/R]}` and
`𝒮_G ⟶ 𝒮_U`, and the cospan `I_{[U/R]} ⟶ [U/R] ← 𝒮_U`. After aligning Hom-universes
these form a cone on `(inertia.forget, atlas)`.
-/

@[expose] public section

-- Module visibility: the exposed constructors use private Prop-valued compatibility laws.
-- Their objects and maps remain explicit; this option permits only those private proof references.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.GroupoidAlgebraicSpace CategoryTheory.Limits Opposite
open CategoryTheory.Bicategory CategoryTheory.Functor
open Functor.IsFibered.InGroupoids.Stackification
open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidAlgebraicSpace

variable {S : Scheme.{u}} {B : AlgebraicSpace S} (G : GroupoidAlgebraicSpace B)

-- Elaborating the explicit relative-inertia morphism requires reducing its bundled endpoints.

end AlgebraicGeometry.GroupoidAlgebraicSpace
