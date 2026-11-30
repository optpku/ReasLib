/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.OpenSubspace.Support
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.LocalRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.CodimensionZero
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Finite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.LocallyQuasiFinite.Locality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Fiber

/-!
# Generically finite morphisms of algebraic spaces

For a quasi-separated finite-type morphism of algebraic spaces, finiteness of a
field-valued fibre over a codimension-zero point is equivalent to pointwise
quasi-finiteness over that point and to finiteness of the morphism after
shrinking the target to an open subspace. If the target is decent, these are
also equivalent to finiteness of the set-theoretic fibre.

A locally finite type morphism to a decent target with finite codimension-zero
point sets satisfying `f⁻¹(Y⁰) = X⁰` is finite over a dense open of the target
if it is quasi-compact or separated.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace

end AlgebraicGeometry.AlgebraicSpace
