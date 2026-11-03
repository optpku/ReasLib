/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import ReasLib.AlgebraicGeometry.GroupoidsOver.InfinitesimalDeformation

/-!
# Pullback of lifts along a change of rings

An `S`-algebra map `A ⟶ B` and an `A`-linear map `M ⟶ N` induce a ring map
`A[M] ⟶ B[N]`, hence an identity-1-morphism pullback of lift categories. The
same construction applies to a commutative square of first-order thickenings.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open AlgebraicGeometry.Deformation
open TrivSqZeroExt
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

end AlgebraicGeometry.GroupoidsOver
