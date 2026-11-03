/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocalCompleteIntersection.Lifting
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry (Scheme AlgebraicSpace)
open AlgebraicGeometry.AlgebraicSpace

universe u

/- Lemma 97.15.2: Let `U ⊂ U'` be a first-order thickening of affine algebraic
spaces. Let `X'` be an algebraic space flat over `U'`, and let `X` be cartesian
as `U ×_{U'} X'`. Let `Z ⟶ U` be finite locally free of degree `d`, and let
`f : Z ⟶ X` be unramified and a local complete intersection morphism. Then
there exist an algebraic space `Z'` and maps filling a commutative diagram
`(Z ⊂ Z') ⟶ (X ⊂ X')` over `(U ⊂ U')` such that `Z' ⟶ U'` is finite locally
free of degree `d` and `Z` is cartesian as `U ×_{U'} Z'`. -/

