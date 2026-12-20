/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Prime
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Weil
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.AffineQuadricCone.Basic

/-!
# The ruling Weil divisor `[x = 0, z = 0]` on the affine quadric cone

The ideal `(x, z)` cuts out a prime divisor on the affine quadric cone.
The associated ruling Weil divisor has coefficient `1` along that divisor.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace AlgebraicGeometry.AffineQuadricCone

/-- The ruling ideal `(x, z)` in the coordinate ring of the affine quadric cone. -/
def rulingIdeal (k : Type u) [Field k] : Ideal (CoordinateRing k) :=
  Ideal.span {xBar k, zBar k}

/-- The ideal sheaf on the affine quadric cone associated to the ruling ideal `(x, z)`. -/
def rulingIdealSheaf (k : Type u) [Field k] : (scheme k).IdealSheafData :=
  Scheme.idealSheafDataOfIdealOnSpec (rulingIdeal k)

end AlgebraicGeometry.AffineQuadricCone
