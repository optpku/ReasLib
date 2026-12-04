/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Basic

/-!
# Affine schemes and groupoids over schemes

This module re-exports affine schemes, including their description as spectra of
commutative rings, and the basic theory of categories fibred in groupoids over
a base scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Bicategory

universe u

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicStack
