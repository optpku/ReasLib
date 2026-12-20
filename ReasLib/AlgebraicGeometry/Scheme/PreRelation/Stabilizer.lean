/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.PreRelation.Pullback

/-!
# Stabilizers of pre-relations

This module defines the stabilizer of a pre-relation and its canonical compatibility with
base change.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PreRelation

/-- The stabilizer of a pre-relation is its pullback along the diagonal. -/
def stabilizer {S : Scheme.{u}} {U : Over S} (P : PreRelation U) : Over U :=
  (Over.pullback (diag U)).obj P

/-- The canonical map from the stabilizer to the arrow object of the pre-relation. -/
def stabilizerToArrows {S : Scheme.{u}} {U : Over S} (P : PreRelation U) :
    P.stabilizer.left ⟶ P.left :=
  Limits.pullback.fst P.hom (diag U)

/-- The stabilizer of a pulled-back pre-relation is canonically the pullback of its
stabilizer. -/
def stabilizerPullbackIso {S : Scheme.{u}} {U U' : Over S} (P : PreRelation U)
    (g : U' ⟶ U) :
    (P.pullback g).stabilizer ≅ (Over.pullback g).obj P.stabilizer :=
  (Over.pullbackComp (diag U') (prod.map g g)).symm.app P ≪≫
    eqToIso (congrArg (fun h : U' ⟶ U ⨯ U ↦ (Over.pullback h).obj P)
      (prod.diag_map g)) ≪≫
    (Over.pullbackComp g (diag U)).app P

end AlgebraicGeometry.Scheme.PreRelation
