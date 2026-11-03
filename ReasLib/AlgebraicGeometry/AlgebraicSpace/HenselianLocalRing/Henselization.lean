/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Defs
public import ReasLib.AlgebraicGeometry.Scheme.Etale.Neighborhood.Henselization

/-!
# Henselian local rings along elementary étale neighbourhoods

The henselian local ring of a decent algebraic space at a point identifies with the
henselization of the Zariski local ring of any elementary étale neighbourhood.
-/

@[expose] public section

universe u

open AlgebraicGeometry AlgebraicSpace EtaleNeighborhood
open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S} [IsDecent X] {x : Points X}

end AlgebraicGeometry.AlgebraicSpace
