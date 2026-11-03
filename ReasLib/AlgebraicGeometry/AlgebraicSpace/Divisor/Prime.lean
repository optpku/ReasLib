/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.Integral
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Dimension.LocalRing

/-!
# Prime divisors on algebraic spaces

A prime divisor on a decent algebraic space is classified by an irreducible
closed subset of `Points X` of coheight one, via the reduced induced integral
closed subspace on that support.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

namespace PrimeDivisor

variable [IsDecent X]

end PrimeDivisor

end AlgebraicGeometry.AlgebraicSpace
