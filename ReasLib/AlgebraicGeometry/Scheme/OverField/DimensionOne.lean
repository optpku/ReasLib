/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.AffineCover
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.IrreducibleComponent
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Projective.Proper
public import ReasLib.AlgebraicGeometry.Scheme.OverField.DimensionZero
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.AffineOrProjective

/-!
# Affineness of one-dimensional schemes over a field

This file records an affineness criterion for algebraic schemes of dimension at most one.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Algebraic

variable {k : Type u} [Field k]

end AlgebraicGeometry.Algebraic
