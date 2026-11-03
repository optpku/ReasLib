/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.HigherDirectImage.ComplexBaseChange
public import ReasLib.CategoryTheory.InverseSystem.Preorder

/-! Higher direct images of a complex pulled back from one stage of an inverse system. -/

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
noncomputable section
universe u
namespace AlgebraicGeometry.Scheme.Etale

section Pullbacks
variable {I : Type u} [Preorder I] (DX : OrderDual I ⥤ Scheme.{u})
variable [∀ i : I, HasSheafify (DX.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, HasWeakSheafify (DX.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ {T U : Scheme.{u}} (f : U ⟶ T) (G : T.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}),
  (smallEtalePullback f).op.HasLeftKanExtension G]
variable [∀ {T U : Scheme.{u}} (f : U ⟶ T),
  ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
    T.smallEtaleTopology U.smallEtaleTopology).IsRightAdjoint]
variable (i0 : I) (K0 : CochainComplex
  (Sheaf (DX.obj (OrderDual.toDual i0)).smallEtaleTopology AddCommGrpCat.{u}) ℤ)

variable (cX : Cone DX)
variable [HasSheafify cX.pt.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify cX.pt.smallEtaleTopology AddCommGrpCat.{u}]

end Pullbacks

variable {I : Type u} [Preorder I] 
variable (DX DS : OrderDual I ⥤ Scheme.{u})
variable [∀ i : I, HasSheafify (DX.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, HasWeakSheafify (DX.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, HasSheafify (DS.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, HasWeakSheafify (DS.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf (DX.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ i : I, IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf (DS.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ {T U : Scheme.{u}} (f : U ⟶ T)
    (G : T.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}),
    (smallEtalePullback f).op.HasLeftKanExtension G]
variable [∀ {T U : Scheme.{u}} (f : U ⟶ T),
    ((smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u}
      T.smallEtaleTopology U.smallEtaleTopology).IsRightAdjoint]
variable (g : ∀ i : I, DX.obj (OrderDual.toDual i) ⟶ DS.obj (OrderDual.toDual i))
variable (hg : ∀ {i j : I} (hij : i ≤ j),
    OrderDualInverseSystem.transitionMap DX hij ≫ g i =
      g j ≫ OrderDualInverseSystem.transitionMap DS hij)
variable [∀ i : I,
    ((smallEtalePullback (g i)).sheafPushforwardContinuous AddCommGrpCat.{u}
      (DS.obj (OrderDual.toDual i)).smallEtaleTopology
      (DX.obj (OrderDual.toDual i)).smallEtaleTopology).Additive]
variable [∀ i : I,
    Functor.HasRightDerivedFunctor
      (Functor.RightDerived.Cochain.toDerived
        ((smallEtalePullback (g i)).sheafPushforwardContinuous AddCommGrpCat.{u}
          (DS.obj (OrderDual.toDual i)).smallEtaleTopology
          (DX.obj (OrderDual.toDual i)).smallEtaleTopology))
      (HomologicalComplex.quasiIso
        (Sheaf (DX.obj (OrderDual.toDual i)).smallEtaleTopology AddCommGrpCat.{u})
        (ComplexShape.up ℤ))]
variable (cX : Cone DX) (cS : Cone DS)
variable (gX : cX.pt ⟶ cS.pt)
variable (hgX : ∀ i : I,
    cX.π.app (OrderDual.toDual i) ≫ g i = gX ≫ cS.π.app (OrderDual.toDual i))
variable [HasSheafify cS.pt.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify cS.pt.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasSheafify cX.pt.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify cX.pt.smallEtaleTopology AddCommGrpCat.{u}]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf cX.pt.smallEtaleTopology AddCommGrpCat.{u})]
variable [IsGrothendieckAbelian.{u + 1, u + 1, u + 1}
    (Sheaf cS.pt.smallEtaleTopology AddCommGrpCat.{u})]
variable [((smallEtalePullback gX).sheafPushforwardContinuous AddCommGrpCat.{u}
      cS.pt.smallEtaleTopology cX.pt.smallEtaleTopology).Additive]
variable [Functor.HasRightDerivedFunctor
    (Functor.RightDerived.Cochain.toDerived
      ((smallEtalePullback gX).sheafPushforwardContinuous AddCommGrpCat.{u}
        cS.pt.smallEtaleTopology cX.pt.smallEtaleTopology))
    (HomologicalComplex.quasiIso
      (Sheaf cX.pt.smallEtaleTopology AddCommGrpCat.{u}) (ComplexShape.up ℤ))]
variable (i0 : I)
variable (K0 : CochainComplex
    (Sheaf (DX.obj (OrderDual.toDual i0)).smallEtaleTopology AddCommGrpCat.{u}) ℤ)

variable (p : ℤ)

end AlgebraicGeometry.Scheme.Etale
