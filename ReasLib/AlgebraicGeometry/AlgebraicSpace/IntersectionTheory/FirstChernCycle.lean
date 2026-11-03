/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Point.ClosureIntegral
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.GenericSection
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InvertiblePullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Transfer
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.ClosedPushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.WeilDivisor

/-!
# First Chern intersection from point-closure divisors

For a quasi-separated, locally finite type morphism of algebraic spaces to a
universally catenary, quasi-separated base equipped with a dimension function,
intersection with an invertible module sends cycles of degree `k + 1` to Chow
classes of degree `k`.

On the reduced integral closure of a point, pull back the invertible module,
take the divisor of a regular meromorphic section, and push this divisor cycle
forward along the closure inclusion. Coefficient-weighted locally finite sums
of these generators define the operation on general cycles; passing to Chow
classes gives an additive map independent of the meromorphic sections.

This construction uses the cycle and Chow theories of algebraic spaces.
Extending it to more general ringed sites requires corresponding cycle, divisor,
pushforward, and rational-equivalence theories.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.AlgebraicSpace.Hom
open Function Set Topology

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
   [IsQuasiSeparated B]
variable (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
variable (δ : Points B → ℤ) 

end AlgebraicGeometry.AlgebraicSpace.Hom
