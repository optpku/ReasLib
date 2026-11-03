/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.IrreducibleCriteria
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Genus
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.Hyperelliptic

/-!
# Hyperelliptic curves

A proper curve is hyperelliptic when it admits a linear series of degree `2` and
dimension `1`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Curve

/- A proper curve is hyperelliptic when it admits a linear series of degree `2` and
dimension `1`. -/

/- Hyperellipticity is equivalent to the existence of an invertible module of degree `2`
whose space of global sections has dimension at least `2`. -/

end AlgebraicGeometry.Curve
