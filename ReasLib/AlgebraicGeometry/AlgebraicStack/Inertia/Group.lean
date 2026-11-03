/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.RelativeFunctoriality.Stable.Computations
public import ReasLib.CategoryTheory.Inertia.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Inertia
public import ReasLib.AlgebraicGeometry.AlgebraicStack.SpacesOver.Cartesian

/-!
# Group-object structure on relative inertia

Relative inertia of a morphism of algebraic stacks is a group object in the
homotopy 1-category of morphisms representable by algebraic spaces, with unit
the identity section, multiplication by conjugation-composition of fibre
automorphisms, and inversion of fibre automorphisms.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open FiberedCategoryOver.Groupoids
open FiberedCategoryOver.Groupoids.RelativeInertia
open AlgebraicGeometry.SpacesOver
open scoped Bicategory CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.RelativeInertia

open FiberedCategoryOver.Groupoids.RelativeInertia
open AlgebraicGeometry.SpacesOver

section GroupImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped MonoidalCategory

end GroupImplementation

end AlgebraicGeometry.AlgebraicStack.RelativeInertia
