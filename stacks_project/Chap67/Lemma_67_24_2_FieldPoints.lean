/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.FieldPoints

/-!
# Field-valued point comparison API

Typed checks expose the canonical point-comparison API. The structural-map
compatibility names refer to the canonical scheme-realization morphism.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits

namespace AlgebraicGeometry.AlgebraicSpace

namespace Points

end Points

#check (AlgebraicGeometry.AlgebraicSpace.fieldPointsToPoints :
  ∀ {S : Scheme.{u}} {X : AlgebraicSpace S} {K : Type u} [Field K]
    (σ : Spec (.of K) ⟶ S) (p : ofOver (Over.mk σ) ⟶ X),
    Points X)

#check (AlgebraicGeometry.AlgebraicSpace.fieldPointsToPoints_eq :
  ∀ {S : Scheme.{u}} {X : AlgebraicSpace S} {K : Type u}
    [Field K] (σ : Spec (.of K) ⟶ S) (p : ofOver (Over.mk σ) ⟶ X),
    fieldPointsToPoints σ p = Points.mk (FieldValuedPoint.of K σ p))

end AlgebraicGeometry.AlgebraicSpace
