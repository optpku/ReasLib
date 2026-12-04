/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Properties

/-!
# Integral and reduced schemes

This module re-exports Mathlib's basic properties of schemes, including reducedness
and integrality. The API characterizes integral schemes as irreducible reduced
schemes and specializes the criterion for `Spec R` to `R` being an integral domain.
It also relates the Krull dimension of a stalk to the coheight of its point.
-/

@[expose] public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.IsIntegral

end AlgebraicGeometry.IsIntegral
