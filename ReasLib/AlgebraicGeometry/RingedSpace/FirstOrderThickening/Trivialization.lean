/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Splitting
public import ReasLib.AlgebraicGeometry.RingedSpace.FirstOrderThickening.Hom

/-!
# Trivialized first-order thickenings of ringed spaces

A trivialization is a chosen retraction of a first-order thickening.  The
category of trivialized thickenings uses morphisms that preserve the chosen
retractions.
-/

@[expose] public section

open CategoryTheory
open AlgebraicGeometry.RingedSpace
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.IsFirstOrderThickening

/-- A first-order thickening is trivial when it admits a left inverse. -/
class IsTrivial {X X' : RingedSpace.{u}} (i : X ⟶ X') [IsFirstOrderThickening i] : Prop
    extends IsSplitMono i

/-- A split monomorphism that is a first-order thickening is trivial. -/
instance instIsTrivial_of_isSplitMono {X X' : RingedSpace.{u}} (i : X ⟶ X')
    [IsFirstOrderThickening i] [IsSplitMono i] : IsTrivial i where

/-- A trivialization of a first-order thickening is a chosen left inverse. -/
abbrev Trivialization {X X' : RingedSpace.{u}} (i : X ⟶ X') [IsFirstOrderThickening i] :=
  SplitMono i

/-- Package a left inverse of a first-order thickening as a trivialization. -/
abbrev Trivialization.ofRetraction {X X' : RingedSpace.{u}} {i : X ⟶ X'}
    [IsFirstOrderThickening i] (π : X' ⟶ X) (hπ : i ≫ π = 𝟙 X) :
    Trivialization i :=
  ⟨π, hπ⟩

/-- A splitting of the transported structure-sheaf map. -/
def IsAlgebraSplitting {X X' : RingedSpace.{u}} (i : X ⟶ X') [IsFirstOrderThickening i]
    (σ : X.presheaf ⟶ (CategoryTheory.inv i.hom.base) _* X'.presheaf) : Prop :=
  σ ≫ (TopCat.Presheaf.pushforward CommRingCat.{u}
        (CategoryTheory.inv i.hom.base)).map i.hom.c ≫
      eqToHom
        (congrArg
          (fun f : X.carrier ⟶ X.carrier =>
            (TopCat.Presheaf.pushforward CommRingCat.{u} f).obj X.presheaf)
          (IsIso.hom_inv_id i.hom.base)) = 𝟙 X.presheaf

/-- The morphism of ringed spaces associated to a splitting. -/
def ofSplitting {X X' : RingedSpace.{u}} (i : X ⟶ X') [IsFirstOrderThickening i]
    (σ : X.presheaf ⟶ (CategoryTheory.inv i.hom.base) _* X'.presheaf) : X' ⟶ X :=
  InducedCategory.homMk
    { base := CategoryTheory.inv i.hom.base
      c := σ }

/-- The type of trivialized first-order thickenings of `X`. -/
def Trivialized (X : RingedSpace.{u}) :=
  Σ' (ambient : RingedSpace.{u}),
    Σ' (inclusion : X ⟶ ambient),
      Σ' (_ : IsFirstOrderThickening inclusion), SplitMono inclusion

/-- Construct a trivialized first-order thickening from its data. -/
def Trivialized.mk {X : RingedSpace.{u}} (ambient : RingedSpace.{u})
    (inclusion : X ⟶ ambient) [h : IsFirstOrderThickening inclusion]
    (trivialization : SplitMono inclusion) : Trivialized X :=
  ⟨ambient, inclusion, h, trivialization⟩

/-- The ambient ringed space of a trivialized first-order thickening. -/
def Trivialized.ambient {X : RingedSpace.{u}} (T : Trivialized X) : RingedSpace.{u} := T.1

/-- The inclusion of the base into a trivialized first-order thickening. -/
def Trivialized.inclusion {X : RingedSpace.{u}} (T : Trivialized X) : X ⟶ T.ambient := T.2.1

/-- The first-order thickening evidence stored in a trivialized object. -/
instance Trivialized.isFirstOrder {X : RingedSpace.{u}} (T : Trivialized X) :
    IsFirstOrderThickening T.inclusion := T.2.2.1

/-- The chosen retraction of a trivialized first-order thickening. -/
def Trivialized.trivialization {X : RingedSpace.{u}} (T : Trivialized X) :
    SplitMono T.inclusion := T.2.2.2

/-- Morphisms of trivialized thickenings preserve the chosen retractions. -/
def Trivialized.Hom {X : RingedSpace.{u}} (T₁ T₂ : Trivialized X) :=
  { f : @AlgebraicGeometry.RingedSpace.IsFirstOrderThickening.Hom
        X T₁.ambient T₂.ambient T₁.inclusion T₂.inclusion
        T₁.isFirstOrder T₂.isFirstOrder //
      AlgebraicGeometry.RingedSpace.IsFirstOrderThickening.Hom.hom f ≫
        T₂.trivialization.retraction = T₁.trivialization.retraction }

/-- Package a commuting triangle with its retraction compatibility. -/
def Trivialized.Hom.mk {X : RingedSpace.{u}} {T₁ T₂ : Trivialized X}
    (f : @AlgebraicGeometry.RingedSpace.IsFirstOrderThickening.Hom
      X T₁.ambient T₂.ambient T₁.inclusion T₂.inclusion
      T₁.isFirstOrder T₂.isFirstOrder)
    (h : f.hom ≫ T₂.trivialization.retraction = T₁.trivialization.retraction) :
    Trivialized.Hom T₁ T₂ := ⟨f, h⟩

/-- The underlying first-order-thickening morphism. -/
def Trivialized.Hom.hom {X : RingedSpace.{u}} {T₁ T₂ : Trivialized X}
    (f : Trivialized.Hom T₁ T₂) :
    @AlgebraicGeometry.RingedSpace.IsFirstOrderThickening.Hom
      X T₁.ambient T₂.ambient T₁.inclusion T₂.inclusion
      T₁.isFirstOrder T₂.isFirstOrder := f.1

end AlgebraicGeometry.RingedSpace.IsFirstOrderThickening
