/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Tower
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Henselization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.Functoriality
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.HenselianLocalRing.StrictHenselization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocalRing.Neighborhood
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map
public import ReasLib.RingTheory.Henselian.Henselization.Comparison
public import ReasLib.RingTheory.Henselian.StrictHenselization.Comparison
public import ReasLib.RingTheory.RingHom.Local.Residue

/-!
# Local-ring comparisons along elementary étale neighbourhood maps

A pointed pullback neighbourhood gives compatible maps on Zariski stalks,
henselizations, and geometric strict henselizations, identifying the resulting
diagram with the henselian and étale local rings of the original spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace CategoryTheory.Limits
open IsLocalRing

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} [IsDecent X] [IsDecent Y]
variable (f : X ⟶ Y) {x : Points X} 

end AlgebraicGeometry.AlgebraicSpace.EtaleNeighborhood
