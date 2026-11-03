/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.Cone
public import ReasLib.CategoryTheory.Bicategory.Limits.PseudoPullback.PseudoCone.Bilimit
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.AbsoluteTransformations.Maps.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Functoriality.Construction
public import ReasLib.CategoryTheory.Inertia.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Inertia.Presentation
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Presentation

/-!
# Stabilizer square of a presentation of an algebraic stack

A presentation `P : [U/R] ⟶ X` determines a 2-commutative square in
`GroupoidsOver S` with vertices `𝒮_G`, `𝒮_U`, `I_X`, and `X`, where `G/U` is
the stabilizer group algebraic space of the presenting groupoid.
-/

@[expose] public section

-- Public constructions retain private pointwise definitions and compatibility proofs.
-- This visibility option exposes their explicit formulas without making those details public API.
set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry AlgebraicSpace Opposite
open AlgebraicGeometry.AlgebraicStack GroupoidAlgebraicSpace
open Bicategory
open FiberedCategoryOver.Groupoids
open FiberedCategoryOver.Groupoids.Inertia
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.Inertia

variable {S : Scheme.{u}} {X : GroupoidsOver S}  

end AlgebraicGeometry.AlgebraicStack.Inertia
