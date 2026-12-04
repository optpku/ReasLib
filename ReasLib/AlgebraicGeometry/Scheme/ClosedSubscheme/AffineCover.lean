/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversallyClosed.AffineDescent

/-!
# Closed immersions and affine descent

This module re-exports the theory of closed immersions, including the construction of
closed subschemes from ideal sheaves and the description of closed immersions between
affine schemes by surjections on global sections. It also exports affine descent
infrastructure through the module on universally closed morphisms.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

end AlgebraicGeometry.Scheme
