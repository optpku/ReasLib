/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Curve.RiemannHurwitz
public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Clifford
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Birational.SurfaceFactorization
public import ReasLib.AlgebraicGeometry.Scheme.Module.Intersection.HodgeIndex
public import ReasLib.AlgebraicGeometry.Curve.HasseWeil
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Hom
open AlgebraicGeometry.Scheme.IdealSheafData
open AlgebraicGeometry.Scheme.Modules
open AlgebraicGeometry.Scheme.Modules.Intersection
open AlgebraicGeometry.SchemeOverField
open scoped AlgebraicGeometry

universe u

/- Exercise 111.61.2 (Theorems) (1): Riemann–Hurwitz for a finite separable morphism of
smooth proper curves: `2 * gX - 2 = (2 * gY - 2) * deg(f) + deg(R)`, where `R` is the
effective Cartier divisor defined by the Kähler different. -/

/- Exercise 111.61.2 (Theorems) (2): Clifford's theorem for a special invertible module
on a smooth projective geometrically irreducible curve: twice the zeroth cohomology
finrank is at most the degree plus two. -/

/- Exercise 111.61.2 (Theorems) (3): a proper birational morphism between integral
Noetherian regular schemes of dimension `2` is the composite of an endpoint isomorphism
and a finite sequence of blowups at closed points. -/

/- Exercise 111.61.2 (Theorems) (4): Hodge index theorem on a smooth projective surface:
if `H` is ample invertible and `D` is invertible with vanishing intersection number against
`H`, then the self-intersection of `D` is nonpositive. -/

/- Exercise 111.61.2 (Theorems) (5): Riemann hypothesis for a smooth projective
geometrically irreducible curve over a finite field: the Hasse–Weil bound
`|#X(L) - q^n - 1| ^ 2 ≤ 4 * g^2 * q^n` for a degree-`n` extension `L / k`. -/

