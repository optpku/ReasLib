/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Abelian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FibrePower
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism
public import Mathlib.CategoryTheory.CommSq
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Closed.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleLocal
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FieldPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FreeQuotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.GlobalSections
public import ReasLib.RepresentationTheory.PermutationSign

/-! # Permutation actions on off-diagonal sections -/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

section Generic
universe v w z
variable {C : Type v} [Category C] {D : Type w} [Category D] {E : Type z} [Category E]

private theorem offDiagonalWhiskerLeft_comp_eqToHom (A B T : C ⥤ C) (P : Cᵒᵖ ⥤ D) (M : D)
    (w : (Functor.const Cᵒᵖ).obj M ⟶ P)
    (hA : A.op ⋙ P = P) (hB : B.op ⋙ P = P) (hT : T.op ⋙ P = P)
    (hAB : A ⋙ B = T) :
    Functor.whiskerLeft A.op (Functor.whiskerLeft B.op w ≫ eqToHom hB) ≫ eqToHom hA =
      Functor.whiskerLeft T.op w ≫ eqToHom hT := by
  subst T
  rw [Functor.whiskerLeft_comp]
  change (Functor.whiskerLeft (A ⋙ B).op w ≫
      ((Functor.whiskeringLeft _ _ _).obj A.op).map (eqToHom hB)) ≫ eqToHom hA = _
  rw [eqToHom_map, Category.assoc]
  exact congrArg (fun k => Functor.whiskerLeft (A ⋙ B).op w ≫ k)
    (eqToHom_trans _ hA)

private theorem offDiagonalPushforward_eqToIso_hom (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    {A B : C ⥤ D} [A.IsContinuous J K] [B.IsContinuous J K] (p : A = B)
    (F : Sheaf K E) (h : A.op ⋙ F.obj = B.op ⋙ F.obj) :
    ((Functor.sheafPushforwardContinuousIso (eqToIso p) E J K).hom.app F).hom =
      eqToHom h := by
  subst B
  ext V
  simp [Functor.sheafPushforwardContinuousIso, Functor.sheafPushforwardContinuousNatTrans]
  rfl

private theorem offDiagonalWhiskerLeft_id_eqToHom (A : C ⥤ C) (P : Cᵒᵖ ⥤ D) (M : D)
    (w : (Functor.const Cᵒᵖ).obj M ⟶ P) (hA : A.op ⋙ P = P) (hId : A = 𝟭 C) :
    Functor.whiskerLeft A.op w ≫ eqToHom hA = w := by
  subst A
  exact Category.comp_id w
end Generic

end AlgebraicGeometry.AlgebraicSpace
