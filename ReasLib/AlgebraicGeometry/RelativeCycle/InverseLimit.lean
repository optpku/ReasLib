/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Colimit.DirectLimit
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Order.DirectedInverseSystem
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberCycleFamily
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.Specialization
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Effective
public import ReasLib.AlgebraicGeometry.RelativeCycle.Operations
public import ReasLib.Order.DirectLimit.Tail

/-!
# Relative cycle groups along a directed inverse limit

This module names the directed system of groups `z(X_i/S_i, r)` obtained by
base change of a finite type morphism `X_0 ⟶ S_0` along a directed inverse
system of Noetherian schemes, together with the cocone legs into `z(X/S, r)`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeCycle.InverseLimit

section Stage

variable {I : Type u} [Preorder I]
variable (D : OrderDual I ⥤ Scheme.{u})
variable (i0 : I) {X0 : Scheme.{u}} (f0 : X0 ⟶ D.obj i0)

/-- The structure morphism `X_i ⟶ S_i` of the chosen pullback
`X_i = S_i ×_{S_0} X_0`. -/
def stageHom (i : Set.Ici i0) :
    pullback f0 (D.map (homOfLE i.2)) ⟶ D.obj i.1 :=
  pullback.snd f0 (D.map (homOfLE i.2))

variable [∀ j, IsNoetherian (D.obj j)] [f0.FiniteType]

/-- The chosen stage morphism `X_i ⟶ S_i` is locally of finite type. -/
instance instLocallyOfFiniteType_stageHom (i : Set.Ici i0) :
    LocallyOfFiniteType (stageHom D i0 f0 i) :=
  inferInstanceAs
    (LocallyOfFiniteType (pullback.snd f0 (D.map (homOfLE i.2))))

/-- Nested base change of a stage morphism remains locally of finite type. -/
instance instLocallyOfFiniteType_stageHom_pullbackSnd
    (i : Set.Ici i0) {S' : Scheme.{u}} (g : S' ⟶ D.obj i.1) :
    LocallyOfFiniteType (pullback.snd (stageHom D i0 f0 i) g) :=
  inferInstance

variable (r : ℕ)

/-- Functoriality of the inverse system on composites of structure maps
`S_j ⟶ S_i ⟶ S_0`. -/
theorem transition_base_comp {i j : Set.Ici i0} (hij : i ≤ j) :
    D.map (homOfLE hij) ≫ D.map (homOfLE i.2) = D.map (homOfLE j.2) := by
  rw [← D.map_comp]
  rfl

/-- The associator identifying `S_j ×_{S_i} X_i` with `X_j = S_j ×_{S_0} X_0`. -/
def assocIso {i j : Set.Ici i0} (hij : i ≤ j) :
    pullback (stageHom D i0 f0 i) (D.map (homOfLE hij)) ≅
      pullback f0 (D.map (homOfLE j.2)) :=
  pullbackLeftPullbackSndIso f0 (D.map (homOfLE i.2)) (D.map (homOfLE hij)) ≪≫
    pullback.congrHom rfl (transition_base_comp D i0 hij)

/-- The stage associator is a morphism over `S_j`. -/
theorem assocIso_hom_snd {i j : Set.Ici i0} (hij : i ≤ j) :
    (assocIso D i0 f0 hij).hom ≫ stageHom D i0 f0 j =
      pullback.snd (stageHom D i0 f0 i) (D.map (homOfLE hij)) := by
  simp [assocIso, stageHom, Category.assoc, pullback.map, pullback.lift_snd]

end Stage

section Limit

variable {I : Type u} [Preorder I]
variable (D : OrderDual I ⥤ Scheme.{u}) (c : Cone D)
variable [∀ j, IsNoetherian (D.obj j)] [IsNoetherian c.pt]
variable (i0 : I) {X0 : Scheme.{u}} (f0 : X0 ⟶ D.obj i0) [f0.FiniteType]

/-- The structure morphism `X ⟶ S` of the chosen pullback `X = S ×_{S_0} X_0`. -/
def limitHom : pullback f0 (c.π.app i0) ⟶ c.pt :=
  pullback.snd f0 (c.π.app i0)

/-- The chosen limit morphism `X ⟶ S` is locally of finite type. -/
instance instLocallyOfFiniteType_limitHom :
    LocallyOfFiniteType (limitHom D c i0 f0) :=
  inferInstanceAs (LocallyOfFiniteType (pullback.snd f0 (c.π.app i0)))

/-- Nested base change of a stage morphism along a limit projection remains
locally of finite type. -/
instance instLocallyOfFiniteType_legDomain (i : Set.Ici i0) :
    LocallyOfFiniteType (pullback.snd (stageHom D i0 f0 i) (c.π.app (i : I))) :=
  MorphismProperty.pullback_snd (stageHom D i0 f0 i) (c.π.app (i : I))
    (instLocallyOfFiniteType_stageHom D i0 f0 i)

variable (r : ℕ)

/-- The cone identity `S ⟶ S_i ⟶ S_0` equals the distinguished projection
`S ⟶ S_0`. -/
theorem leg_base_comp (i : Set.Ici i0) :
    c.π.app (i : I) ≫ D.map (homOfLE i.2) = c.π.app i0 :=
  c.w (homOfLE i.2)

/-- The associator identifying `S ×_{S_i} X_i` with `X = S ×_{S_0} X_0`. -/
def legAssocIso (i : Set.Ici i0) :
    pullback (stageHom D i0 f0 i) (c.π.app (i : I)) ≅ pullback f0 (c.π.app i0) :=
  pullbackLeftPullbackSndIso f0 (D.map (homOfLE i.2)) (c.π.app (i : I)) ≪≫
    pullback.congrHom rfl (c.w (homOfLE i.2))

/-- The limit associator is a morphism over `S`. -/
theorem legAssocIso_hom_snd (i : Set.Ici i0) :
    (legAssocIso D c i0 f0 i).hom ≫ limitHom D c i0 f0 =
      pullback.snd (stageHom D i0 f0 i) (c.π.app (i : I)) := by
  set_option backward.isDefEq.respectTransparency false in
    simp [legAssocIso, limitHom, stageHom, Category.assoc, pullback.map, pullback.lift_snd]

-- Cone projections do not determine the cone during instance synthesis, so the
-- nested-pullback property certificate is supplied explicitly in the transport maps.

variable [Nonempty I] [IsDirected I (· ≤ ·)]
variable [∀ {j j' : I} (h : j ≤ j'), IsAffineHom (D.map (homOfLE h))]

end Limit

end AlgebraicGeometry.RelativeCycle.InverseLimit
