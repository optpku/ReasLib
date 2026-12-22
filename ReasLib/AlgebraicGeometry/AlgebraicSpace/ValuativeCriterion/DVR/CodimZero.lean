/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ValuativeCriterion.DVR
public import ReasLib.Topology.KrullDimension.Local
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.FieldPoints

/-!
# DVR existence and uniqueness at codimension-zero points

Existence and uniqueness of dotted lifts for discrete valuation ring valuative
squares can be restricted to those whose generic image is a point of local-ring
dimension `0`. The DVR valuative criterion at these points combines both conditions.
-/

@[expose]
public section

open CategoryTheory AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace ValuativeCommSq

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S} {f : X ⟶ Y}

/-- The image in `|X|` of the generic map `Spec(K) ⟶ X` of a valuative square. -/
def sourceSpacePoint (sq : ValuativeCommSq f) : Points X :=
  fieldPointsToPoints
    (Spec.map (CommRingCat.ofHom (algebraMap sq.R sq.K)) ≫ sq.structureHom) sq.i₁

end ValuativeCommSq

namespace ValuativeCriterion.DVR.UniquenessAtCodimZero

end ValuativeCriterion.DVR.UniquenessAtCodimZero

namespace ValuativeCriterion.DVR.ExistenceAtCodimZero

end ValuativeCriterion.DVR.ExistenceAtCodimZero

namespace ValuativeCriterion.DVR.AtCodimZero

end ValuativeCriterion.DVR.AtCodimZero

end AlgebraicGeometry.AlgebraicSpace
