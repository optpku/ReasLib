/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.CoefficientLift
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.CellReplacement.Functorial
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorScalarExtension
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction.Adjunction
public import ReasLib.CategoryTheory.Functor.Derived.Adjunction.Restriction
public import Mathlib.Algebra.Homology.BifunctorShift
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.QuasiIso
public import ReasLib.Algebra.Homology.HomotopyCategory.KFlat.TermwiseFlat.QuasiIso
public import ReasLib.CategoryTheory.MorphismProperty.IsPreservedBy
public import Mathlib.CategoryTheory.Localization.Opposite
public import ReasLib.CategoryTheory.Functor.Derived.Deformation
public import ReasLib.CategoryTheory.DerivedCategory.Functor.KInjectiveModel.Homotopy

/-! # Derived module functors with lifted coefficients -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

set_option backward.privateInPublic true
set_option backward.isDefEq.respectTransparency false

universe u

namespace RingedSite.Hom.DerivedExistence

section PullbackModel

universe h vH

end PullbackModel

section DualWitness

universe c₁ c₂ c₃ v₁ v₂ v₃

/-- Opposite universal extension maps give the dual universal maps with their original components. -/
private def dualWitness {C : Type c₁} {D : Type c₂} {H : Type c₃}
    [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} H]
    (L : C ⥤ D) (F : C ⥤ H) (T : D ⥤ H) (c : (L ⋙ T).op ⟶ F.op)
    (w : (Functor.RightExtension.mk (L := L.op) (F := F.op) T.op c).IsUniversal) :
    (Functor.LeftExtension.mk T c.removeOp).IsUniversal := by
  let lift (E : Functor.LeftExtension L F) : T ⟶ E.right :=
    (w.lift (Functor.RightExtension.mk E.right.op (NatTrans.op E.hom))).removeOp
  have fac (E : Functor.LeftExtension L F) :
      c.removeOp ≫ Functor.whiskerLeft L (lift E) = E.hom := by
    ext A
    exact congrArg (fun t ↦ (t.app (Opposite.op A)).unop)
      (w.fac (Functor.RightExtension.mk E.right.op (NatTrans.op E.hom)))
  refine IsInitial.ofUniqueHom (fun E ↦ StructuredArrow.homMk (lift E) (fac E)) ?_
  intro E m
  apply StructuredArrow.hom_ext
  have hm : Functor.whiskerLeft L.op (NatTrans.op m.right) ≫ c = (NatTrans.op E.hom) := by
    ext A
    exact congrArg (fun t ↦ t.app A.unop) (StructuredArrow.w m)
  have h := w.hom_ext (hm.trans (w.fac
    (Functor.RightExtension.mk E.right.op (NatTrans.op E.hom))).symm)
  ext A
  exact congrArg (fun t ↦ (t.app (Opposite.op A)).unop) h

end DualWitness

section RightModel

universe w uC vC uD vD wC wD h vH

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  [IsGrothendieckAbelian.{w} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

end RightModel

end RingedSite.Hom.DerivedExistence
