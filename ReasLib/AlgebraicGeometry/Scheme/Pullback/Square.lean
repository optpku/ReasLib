/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Fiber products of schemes

This module re-exports Mathlib's construction of scheme pullbacks. For affine
schemes the construction uses tensor products of coordinate rings, and in general
it glues fiber products over an open cover. The exports include the pullback
projections and their universal property.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Scheme.Pullback

variable {X T S : Scheme.{u}}

end AlgebraicGeometry.Scheme.Pullback
