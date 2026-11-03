/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.Unibranch
public import ReasLib.Topology.IrreducibleComponents.AtPoint
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Defs

/-!
# Unique minimal primes of henselian local rings of decent algebraic spaces

On a decent algebraic space, unique minimal primes of stalks of elementary étale
neighbourhoods, unique irreducible components through the selected points,
unibranchness of those local rings, and unique minimal primes of the henselian
local ring are equivalent.
-/

@[expose] public section

universe u

open AlgebraicGeometry AlgebraicSpace TopologicalSpace EtaleNeighborhood

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} (X : AlgebraicSpace S) [IsDecent X] (x : Points X)

end AlgebraicGeometry.AlgebraicSpace
