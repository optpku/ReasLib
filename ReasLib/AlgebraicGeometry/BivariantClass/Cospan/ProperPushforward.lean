/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.EpiMono
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.AssociatedCycle
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Principal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.LocallyPrincipal
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Topology.IrreducibleCloseds.Soberification.Basic
public import ReasLib.Topology.Noetherian.Basic
import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Affine
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FunctionField.Units
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.PointClosure.Finiteness
public import ReasLib.AlgebraicGeometry.AlgebraicCycle.Fundamental
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ClassGroup
public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.RegularMeromorphicSection
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.TopSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Pullback.Monoidal
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.OrderOfVanishing.MeromorphicSection
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Factorization
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Lattice
public import ReasLib.AlgebraicGeometry.Scheme.Module.ZeroScheme
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Fiber.ResidueField
import ReasLib.AlgebraicGeometry.Scheme.Morphism.Flat

/-!
# Base change of proper maps for cospan pushforward

For a morphism `f : X₂ ⟶ X₁` of schemes over `S` and a map `Z' ⟶ X₁`,
`properBaseChangeMap` compares the pullback of `f` with the pullback of the
identity of `X₁` along the same map. Its composites with the target projections
are the source projection to `X₂` followed by `f` and the source projection to
`Z'`, respectively.

The comparison is proper when `f` is proper. A further base change of `Z'`
gives a cartesian square of comparison maps.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.BivariantClass.Cospan

/-- The two composites defining the pullback of a proper morphism along an
identity-leg pullback agree. -/
theorem properBaseChangeMap_comm
    {S : Scheme.{u}} {X₁ X₂ Z' Y' : Over S} (f : X₂ ⟶ X₁) (g : Z' ⟶ X₁)
    (iY : Y' ⟶ X₂) (qY : Y' ⟶ Z')
    (squareY : IsPullback iY.left qY.left f.left g.left) :
    (iY.left ≫ f.left) ≫ (𝟙 X₁ : X₁ ⟶ X₁).left = qY.left ≫ g.left := by
  simpa using squareY.w

/-- The displayed base-change comparison respects the maps to the base scheme. -/
theorem properBaseChangeMap_over
    {S : Scheme.{u}} {X₁ X₂ Z' X' Y' : Over S} (f : X₂ ⟶ X₁) (g : Z' ⟶ X₁)
    (iX : X' ⟶ X₁) (qX : X' ⟶ Z')
    (squareX : IsPullback iX.left qX.left (𝟙 X₁ : X₁ ⟶ X₁).left g.left)
    (iY : Y' ⟶ X₂) (qY : Y' ⟶ Z')
    (squareY : IsPullback iY.left qY.left f.left g.left) :
    squareX.lift (iY.left ≫ f.left) qY.left
        (properBaseChangeMap_comm f g iY qY squareY) ≫ X'.hom = Y'.hom := by
  rw [← qX.w, ← Category.assoc, squareX.lift_snd, qY.w]

/-- The base-changed map from the pullback of `f` to a displayed pullback of the
identity of its target. -/
def properBaseChangeMap
    {S : Scheme.{u}} {X₁ X₂ Z' X' Y' : Over S} (f : X₂ ⟶ X₁) (g : Z' ⟶ X₁)
    (iX : X' ⟶ X₁) (qX : X' ⟶ Z')
    (squareX : IsPullback iX.left qX.left (𝟙 X₁ : X₁ ⟶ X₁).left g.left)
    (iY : Y' ⟶ X₂) (qY : Y' ⟶ Z')
    (squareY : IsPullback iY.left qY.left f.left g.left) : Y' ⟶ X' :=
  Over.homMk
    (squareX.lift (iY.left ≫ f.left) qY.left (properBaseChangeMap_comm f g iY qY squareY))
    (properBaseChangeMap_over f g iX qX squareX iY qY squareY)

/-- The base-changed proper map has the expected projection to the source of the
identity leg. -/
theorem properBaseChangeMap_fst
    {S : Scheme.{u}} {X₁ X₂ Z' X' Y' : Over S} (f : X₂ ⟶ X₁) (g : Z' ⟶ X₁)
    (iX : X' ⟶ X₁) (qX : X' ⟶ Z')
    (squareX : IsPullback iX.left qX.left (𝟙 X₁ : X₁ ⟶ X₁).left g.left)
    (iY : Y' ⟶ X₂) (qY : Y' ⟶ Z')
    (squareY : IsPullback iY.left qY.left f.left g.left) :
    (properBaseChangeMap f g iX qX squareX iY qY squareY).left ≫ iX.left =
      iY.left ≫ f.left := by
  exact squareX.lift_fst _ _ _

/-- The base-changed proper map has the expected projection to the varying middle
scheme. -/
theorem properBaseChangeMap_snd
    {S : Scheme.{u}} {X₁ X₂ Z' X' Y' : Over S} (f : X₂ ⟶ X₁) (g : Z' ⟶ X₁)
    (iX : X' ⟶ X₁) (qX : X' ⟶ Z')
    (squareX : IsPullback iX.left qX.left (𝟙 X₁ : X₁ ⟶ X₁).left g.left)
    (iY : Y' ⟶ X₂) (qY : Y' ⟶ Z')
    (squareY : IsPullback iY.left qY.left f.left g.left) :
    (properBaseChangeMap f g iX qX squareX iY qY squareY).left ≫ qX.left = qY.left := by
  exact squareX.lift_snd _ _ _

/-- A further base change of the middle scheme gives a cartesian square of the
displayed comparison maps. -/
private theorem properBaseChangeMap_innerSquare
    {S : Scheme.{u}} {X₁ X₂ Z' X' Y' Z'' X'' Y'' : Over S}
    (f : X₂ ⟶ X₁) (g : Z' ⟶ X₁) (iX : X' ⟶ X₁) (qX : X' ⟶ Z')
    (squareX : IsPullback iX.left qX.left (𝟙 X₁ : X₁ ⟶ X₁).left g.left)
    (iY : Y' ⟶ X₂) (qY : Y' ⟶ Z')
    (squareY : IsPullback iY.left qY.left f.left g.left)
    (h : Z'' ⟶ Z') (jX : X'' ⟶ X') (qX' : X'' ⟶ Z'')
    (innerX : IsPullback jX.left qX'.left qX.left h.left)
    (jY : Y'' ⟶ Y') (qY' : Y'' ⟶ Z'')
    (innerY : IsPullback jY.left qY'.left qY.left h.left) :
    IsPullback jY.left
      (properBaseChangeMap f (h ≫ g) (jX ≫ iX) qX' (innerX.paste_horiz squareX)
        (jY ≫ iY) qY' (innerY.paste_horiz squareY)).left
      (properBaseChangeMap f g iX qX squareX iY qY squareY).left jX.left := by
  have w : jY.left ≫ (properBaseChangeMap f g iX qX squareX iY qY squareY).left =
      (properBaseChangeMap f (h ≫ g) (jX ≫ iX) qX' (innerX.paste_horiz squareX)
        (jY ≫ iY) qY' (innerY.paste_horiz squareY)).left ≫ jX.left := by
    apply squareX.hom_ext
    · simp [properBaseChangeMap, Category.assoc]
    · calc
        (jY.left ≫ (properBaseChangeMap f g iX qX squareX iY qY squareY).left) ≫
            qX.left = jY.left ≫ qY.left := by
          rw [Category.assoc, properBaseChangeMap_snd]
        _ = qY'.left ≫ h.left := innerY.w
        _ = ((properBaseChangeMap f (h ≫ g) (jX ≫ iX) qX'
            (innerX.paste_horiz squareX) (jY ≫ iY) qY'
            (innerY.paste_horiz squareY)).left ≫ jX.left) ≫ qX.left := by
          rw [Category.assoc, innerX.w, ← Category.assoc, properBaseChangeMap_snd]
  apply IsPullback.of_bot _ w innerX
  simpa only [properBaseChangeMap_snd] using innerY

/-- A displayed base change of a proper morphism along an identity-leg pullback is
proper. -/
instance properBaseChangeMapIsProper
    {S : Scheme.{u}} {X₁ X₂ Z' X' Y' : Over S} (f : X₂ ⟶ X₁) [IsProper f.left]
    (g : Z' ⟶ X₁) (iX : X' ⟶ X₁) (qX : X' ⟶ Z')
    (squareX : IsPullback iX.left qX.left (𝟙 X₁ : X₁ ⟶ X₁).left g.left)
    (iY : Y' ⟶ X₂) (qY : Y' ⟶ Z')
    (squareY : IsPullback iY.left qY.left f.left g.left) :
    IsProper (properBaseChangeMap f g iX qX squareX iY qY squareY).left := by
  haveI : IsIso qX.left := squareX.isIso_snd_of_isIso
  haveI : IsProper qY.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback squareY inferInstance
  haveI : IsProper
      ((properBaseChangeMap f g iX qX squareX iY qY squareY).left ≫ qX.left) := by
    rw [properBaseChangeMap_snd]
    infer_instance
  exact (MorphismProperty.cancel_right_of_respectsIso (P := @IsProper) _ qX.left).mp
    inferInstance

end AlgebraicGeometry.BivariantClass.Cospan
