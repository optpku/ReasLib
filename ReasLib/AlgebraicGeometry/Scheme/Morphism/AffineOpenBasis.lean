/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# The affine-open basis of a scheme

This module re-exports Mathlib's theory of affine schemes and affine open subschemes.
Every point of a scheme has an affine open neighborhood inside any given open
neighborhood, so the affine opens form a basis. The exports also include the
identification of an affine open with the spectrum of its ring of sections.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
