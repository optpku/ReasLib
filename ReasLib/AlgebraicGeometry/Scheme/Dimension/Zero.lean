/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Connected.TotallyDisconnected

/-!
# Zero-dimensional schemes

Separation properties of a zero-dimensional scheme are equivalent. Under these conditions,
connected components are points and quasi-compact opens are affine.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.Scheme.DimensionZero

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.DimensionZero
