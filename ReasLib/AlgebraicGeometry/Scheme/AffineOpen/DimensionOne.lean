/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Imports for affine opens in dimension one

This module re-exports the Mathlib definitions and results for affine
schemes, affine open subschemes, and ring Krull dimension, which measures
lengths of chains of prime ideals. It also brings together the imports for
Noetherian schemes and quasi-compact and separated morphisms.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsAffine X]
  [∀ x : X, IsNoetherianRing (X.presheaf.stalk x)]

end AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsIntegral X] [X.IsSeparated]

end AlgebraicGeometry.Scheme
