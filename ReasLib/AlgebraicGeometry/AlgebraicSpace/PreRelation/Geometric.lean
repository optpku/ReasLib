/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.SetTheoretic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.PreRelation.Pairings
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Lambda
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType

/-!
# Geometric characterizations of set-theoretic pre-equivalence relations

For a pre-relation on an algebraic space, set-theoretic pre-equivalence is characterized by
the images of the diagonal, flip, and transitivity pairings, and by equivalence relations on
algebraically closed field-valued points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Limits
open scoped Cardinal

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.PreRelation

variable {S : Scheme.{u}} {B : AlgebraicSpace S} {U : Over B}

end AlgebraicGeometry.AlgebraicSpace.PreRelation
