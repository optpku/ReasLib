/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Pushforward
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalRightDerived
public import ReasLib.CategoryTheory.Functor.Derived.Total.Triangulated
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-!
# Derived pushforward and shifts

This module re-exports derived pushforward of modules on algebraic spaces
and its K-injective framework. It also brings together shifts of cochain
complexes in the homotopy category and the general results on commutation
with shifts and preservation of distinguished triangles for total derived
functors.
-/

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules CategoryTheory.Functor CategoryTheory.Pretriangulated
open ComplexShape
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.Modules
variable {S : Scheme.{u}}
variable {X Y : AlgebraicSpace S} (f : X ⟶ Y)

end AlgebraicGeometry.AlgebraicSpace.Modules
