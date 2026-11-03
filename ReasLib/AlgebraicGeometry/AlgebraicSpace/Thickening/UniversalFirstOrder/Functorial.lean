/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.CommSq
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Thickening.UniversalFirstOrder
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.FormallyUnramified
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Functorial

/-!
# Comparison of universal first-order thickenings of algebraic spaces

A commutative square of formally unramified morphisms of algebraic spaces
induces a canonical map of universal first-order thickenings, uniquely
characterized by its compatibility with the closed subspaces and the base.
This map induces the canonical pullback morphism of their conormal sheaves.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder

end AlgebraicGeometry.AlgebraicSpace.IsUniversalFirstOrder
