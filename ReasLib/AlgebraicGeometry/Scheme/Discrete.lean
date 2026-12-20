/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits

/-!
# Affineness of finite discrete schemes

A scheme with finite discrete underlying space is affine. Each point gives an
affine open singleton, obtained by shrinking an affine neighborhood to a basic
open. The scheme is then a finite disjoint union of affine schemes, which is the
spectrum of the product of their coordinate rings.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme

/-- A scheme with finite discrete underlying topological space is affine. -/
theorem isAffine_of_finite_discrete (X : Scheme.{u}) [Finite X] [DiscreteTopology X] :
    IsAffine X := inferInstance

end AlgebraicGeometry.Scheme
