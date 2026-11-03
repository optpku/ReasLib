/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.NeighborhoodMap

/-!
# Functoriality of henselian local rings of decent algebraic spaces
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood IsLocalRing

universe u

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} [IsDecent X] [IsDecent Y]
variable (f : X ⟶ Y) {x : Points X} 

