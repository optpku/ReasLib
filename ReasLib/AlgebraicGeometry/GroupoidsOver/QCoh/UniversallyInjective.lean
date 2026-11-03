/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.QCoh.AffineTensor
public import ReasLib.LinearAlgebra.UniversallyInjective
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Surjective

/-!
# Universal injectivity of evaluated pushforward coefficient maps

A symmetric monoidal functor gives a canonical coefficient linear map into an
evaluated pushforward of the structure module. For a Noetherian algebraic stack
with affine diagonal, a right exact such functor preserving direct sums makes
this map universally injective for a surjective flat morphism from an affine scheme.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicStack CategoryTheory
open CategoryTheory.Limits
open FiberedCategoryOver.Groupoids
open scoped Bicategory TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.QCoh

end AlgebraicGeometry.GroupoidsOver.QCoh
