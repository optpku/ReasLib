/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Basic
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve

/-! # Single-place adelic embeddings -/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme Matrix
open scoped RestrictedProduct

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]
variable (X : SchemeOverField k)
variable [Curve X] [Smooth X.hom]  [GeometricallyIrreducible X.hom]

/-- Closed points have classical decidable equality. -/
instance instDecidableEq_closedPoints : DecidableEq (closedPoints X.left) :=
  Classical.decEq _

end AlgebraicGeometry.SchemeOverField
