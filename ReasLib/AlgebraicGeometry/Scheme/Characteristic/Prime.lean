/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Prime characteristic of schemes

This leaf records that a natural number vanishes on every ring of sections of
a scheme, together with the affine-spectrum and sectionwise compatibility API.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- A scheme has characteristic `p` when `p` vanishes in the ring of sections on every open. -/
class IsCharP (X : Scheme.{u}) (p : ℕ) : Prop where
  cast_eq_zero (U : X.Opens) : (p : Γ(X, U)) = 0

end AlgebraicGeometry.Scheme
