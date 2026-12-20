/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeHom.SpacePair

/-!
# Base change of relative morphism sheaves

The relative-Hom sheaf is compatible with pullback of the base algebraic space.
-/

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeHom

variable {S : Scheme.{u}} {B B' : AlgebraicSpace S}

/-- The chosen fibre product `Y' = B' ×_B Y`, viewed as an object over `B'`. -/
abbrev pullbackObj (Y : Over B) (h : B' ⟶ B) : Over B' :=
  Over.mk (pullback.fst h Y.hom)

/-- The canonical isomorphism `T ×_{B'} Y' ≅ T ×_B Y` obtained by pasting
the fibre-product square defining `Y'`. -/
def fiberIso (Y : Over B) (h : B' ⟶ B) {T : Over S} (a' : ofOver T ⟶ B') :
    pullback a' (pullbackObj Y h).hom ≅ pullback (a' ≫ h) Y.hom :=
  pullbackRightPullbackFstIso h Y.hom a'

end AlgebraicGeometry.AlgebraicSpace.RelativeHom
