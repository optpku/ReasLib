/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Differentials.Conormal.InverseImage
public import ReasLib.AlgebraicGeometry.RingedSite.Module.ChangeOfRings
public import ReasLib.RingTheory.Ideal.Cotangent.Equiv

/-!
# Change of presentation for conormal sheaves

An isomorphism between two presenting ring sheaves which commutes with their maps to a
common quotient ring sheaf induces an explicit isomorphism between the corresponding conormal
sheaves.  Both directions are constructed from the sectionwise maps on ideal cotangent modules.
-/

@[expose] public section

open CategoryTheory
open SheafOfModules.RingedSite.InverseImage

noncomputable section

universe u

namespace SheafOfModules.RingedSite.Conormal.ChangeOfPresentation

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
variable [HasWeakSheafify J CommRingCat.{u}]
variable [HasWeakSheafify J AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable {P P' B : Sheaf J CommRingCat.{u}}

/-- The canonical map from a sheaf to its pushforward along the identity functor. -/
noncomputable def toIdentityPushforward (Q : Sheaf J CommRingCat.{u}) :
    Q ⟶ ((Functor.id C).sheafPushforwardContinuous CommRingCat.{u} J J).obj Q :=
  (Functor.sheafPushforwardContinuousId CommRingCat.{u} J).inv.app Q

/-- The maps to identity pushforward commute with every morphism of ring sheaves. -/
theorem toIdentityPushforward_naturality {Q Q' : Sheaf J CommRingCat.{u}}
    (f : Q ⟶ Q') :
    toIdentityPushforward Q ≫
        ((Functor.id C).sheafPushforwardContinuous CommRingCat.{u} J J).map f =
      f ≫ toIdentityPushforward Q' := by
  simpa only [toIdentityPushforward, Functor.id_obj, Functor.id_map] using
    (Functor.sheafPushforwardContinuousId CommRingCat.{u} J).inv.naturality f |>.symm

/-- The identity-site presentation of the identity morphism of a commutative ring sheaf. -/
noncomputable abbrev identityMap (B : Sheaf J CommRingCat.{u}) :
    B ⟶ ((Functor.id C).sheafPushforwardContinuous CommRingCat.{u} J J).obj B :=
  toIdentityPushforward B

/-- An isomorphism of presenting ring sheaves and a commuting triangle give the adjoint-side
square used by the explicit conormal comparison. -/
theorem square (alpha : P ⟶ B) (alpha' : P' ⟶ B) (e : P ≅ P')
    (h : e.hom ≫ alpha' = alpha) :
    CommSq
      (e.hom ≫ toIdentityPushforward P') alpha
      (((Functor.id C).sheafPushforwardContinuous CommRingCat.{u} J J).map alpha')
      (identityMap B) := by
  refine ⟨?_⟩
  simp only [Category.assoc, toIdentityPushforward_naturality]
  rw [← Category.assoc, h]

end SheafOfModules.RingedSite.Conormal.ChangeOfPresentation
