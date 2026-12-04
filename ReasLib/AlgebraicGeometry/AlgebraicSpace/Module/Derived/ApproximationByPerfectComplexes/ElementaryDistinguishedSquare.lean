/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.ApproximationByPerfectComplexes
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ElementaryDistinguishedSquare
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Affine
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Perfect approximation and elementary distinguished squares

This module collects the imports for approximation by perfect complexes on
algebraic spaces and elementary distinguished squares. In such a square, the
étale map is an isomorphism over the reduced complement of the open immersion.
The module also re-exports affine algebraic spaces, affine morphisms, and
fibre products of algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.HasApproximationByPerfectComplexes

end AlgebraicGeometry.AlgebraicSpace.HasApproximationByPerfectComplexes
