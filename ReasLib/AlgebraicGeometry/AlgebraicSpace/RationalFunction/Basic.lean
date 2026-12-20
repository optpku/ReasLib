/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Ring.MinimalAxioms
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RationalFunction.Operations

/-!
# The ring of rational functions on an algebraic space

The affine line `𝔸¹_S` is a ring object over `S`. Rational functions on an algebraic space
`X` over `S` are rational maps `X ⤏ 𝔸¹_S`, and they inherit addition and multiplication from
this ring-object structure.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TypeCat
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- Addition of morphisms into the affine line. -/
instance instAddHomAffineLine {X : AlgebraicSpace S} : Add (X ⟶ affineLine S) where
  add := homAdd

/-- Multiplication of morphisms into the affine line. -/
instance instMulHomAffineLine {X : AlgebraicSpace S} : Mul (X ⟶ affineLine S) where
  mul := homMul

/-- Negation of morphisms into the affine line. -/
instance instNegHomAffineLine {X : AlgebraicSpace S} : Neg (X ⟶ affineLine S) where
  neg := homNeg

/-- The zero morphism into the affine line. -/
instance instZeroHomAffineLine {X : AlgebraicSpace S} : Zero (X ⟶ affineLine S) where
  zero := homZero X

/-- The unit morphism into the affine line. -/
instance instOneHomAffineLine {X : AlgebraicSpace S} : One (X ⟶ affineLine S) where
  one := homOne X

end AlgebraicGeometry.AlgebraicSpace
