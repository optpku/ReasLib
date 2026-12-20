/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.SchemeRealization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison

/-!
# Field-valued points versus points of algebraic spaces

The structural morphism induces a map from the points of an algebraic space to
its base scheme. Fixed-field points map to underlying points and to compatible
pairs of underlying points and field-valued points.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits

namespace AlgebraicGeometry.AlgebraicSpace

namespace Points

end Points

/-- The point of `|X|` associated to a morphism `Spec K ⟶ X` over `S`. -/
def fieldPointsToPoints {S : Scheme.{u}} {X : AlgebraicSpace S} {K : Type u} [Field K]
    (σ : Spec (.of K) ⟶ S) (p : ofOver (Over.mk σ) ⟶ X) : Points X :=
  Points.mk (FieldValuedPoint.of K σ p)

/-- `fieldPointsToPoints` is the class of the corresponding field-valued point. -/
theorem fieldPointsToPoints_eq {S : Scheme.{u}} {X : AlgebraicSpace S} {K : Type u}
    [Field K] (σ : Spec (.of K) ⟶ S) (p : ofOver (Over.mk σ) ⟶ X) :
    fieldPointsToPoints σ p = Points.mk (FieldValuedPoint.of K σ p) :=
  rfl

end AlgebraicGeometry.AlgebraicSpace
