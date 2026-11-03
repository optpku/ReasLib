/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.DeltaDimension
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.EffectiveCartier
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.Prime
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Irreducible

/-!
# Dimensions of divisors on algebraic spaces

An effective Cartier divisor on an algebraic space has strictly smaller dimension
at each point where the ambient dimension is finite.
On a good integral algebraic space, prime divisors and irreducible components
of effective Cartier divisors have δ-dimension one less than the ambient space.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace TopologicalSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Hom

end Hom

namespace PrimeDivisor

end PrimeDivisor

end AlgebraicGeometry.AlgebraicSpace
