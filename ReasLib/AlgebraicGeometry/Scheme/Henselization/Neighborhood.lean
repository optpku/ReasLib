/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Henselization
public import ReasLib.AlgebraicGeometry.Scheme.GeometricPoint.Map
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import ReasLib.CategoryTheory.Functor.PresheafFiber
public import Mathlib.CategoryTheory.Sites.Point.Category

/-!
# Pointed étale neighborhoods and normalized lifts

Fix a geometric point of a scheme `S`. A `StrictHenselianNeighborhood` records a scheme
over `S` with a specified geometric closed point above the given point. For every object
of the small étale site equipped with a lift of the given point, the structure supplies
a unique morphism over `S` carrying the specified closed point to that lift.
-/

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

universe u

@[expose] public section

set_option backward.privateInPublic true

noncomputable section

namespace AlgebraicGeometry.Scheme

/-- A scheme over a base with a geometric closed point and uniquely normalized
lifts of pointed étale neighborhoods. -/
structure StrictHenselianNeighborhood {S X : Scheme.{u}} (s : GeometricPoint S)
    (p : X ⟶ S) where
  /-- The specified geometric closed point. -/
  closedPoint : Spec (.of s.K) ⟶ X
  /-- The geometric closed point projects to the given point of the base. -/
  closedPoint_over : closedPoint ≫ p = s.hom
  /-- The normalized lift to a pointed étale neighborhood. -/
  lift (U : S.Etale) (point : s.toSmallEtalePoint.fiber.obj U) :
    Over.mk p ⟶ (Etale.forget S).obj U
  /-- The normalized lift preserves the specified geometric point. -/
  lift_closedPoint (U : S.Etale) (point : s.toSmallEtalePoint.fiber.obj U) :
    closedPoint ≫ (lift U point).left = point.left
  /-- Any over-base lift preserving the geometric point is the normalized lift. -/
  lift_unique (U : S.Etale) (point : s.toSmallEtalePoint.fiber.obj U)
      (other : Over.mk p ⟶ (Etale.forget S).obj U)
      (hother : closedPoint ≫ other.left = point.left) : other = lift U point

/-- Construct a pointed scheme with uniquely normalized étale lifts from explicit data. -/
def StrictHenselianNeighborhood.ofLifts {S X : Scheme.{u}} {s : GeometricPoint S}
    {p : X ⟶ S} (closedPoint : Spec (.of s.K) ⟶ X)
    (closedPoint_over : closedPoint ≫ p = s.hom)
    (lift : (U : S.Etale) → s.toSmallEtalePoint.fiber.obj U →
      (Over.mk p ⟶ (Etale.forget S).obj U))
    (lift_closedPoint : ∀ U point, closedPoint ≫ (lift U point).left = point.left)
    (lift_unique : ∀ U point (other : Over.mk p ⟶ (Etale.forget S).obj U),
      closedPoint ≫ other.left = point.left → other = lift U point) :
    StrictHenselianNeighborhood s p :=
  ⟨closedPoint, closedPoint_over, lift, lift_closedPoint, lift_unique⟩

namespace StrictHenselization

variable {S : Scheme.{u}} (s : GeometricPoint S)

/-- Evaluation of functions on a pointed étale neighborhood in the geometric residue field. -/
private def residueEvaluation (U : S.Etale)
    (point : s.toSmallEtalePoint.fiber.obj U) :
    ((S.smallEtaleToScheme.op ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat).obj (op U)) ⟶
      RingCat.of s.K :=
  (forget₂ CommRingCat RingCat).map
    (Scheme.Γ.map point.left.op ≫ (Scheme.ΓSpecIso (.of s.K)).hom)

variable (U : S.Etale) (point : s.toSmallEtalePoint.fiber.obj U)

end StrictHenselization

end AlgebraicGeometry.Scheme

end
