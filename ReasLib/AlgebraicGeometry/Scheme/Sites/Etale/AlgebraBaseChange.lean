/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AlgebraBaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.Pullback
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# Étale sheaves over directed algebra base changes

For a scheme over `Spec A` and a directed diagram of `A`-algebras, this module
constructs the inverse image of an abelian sheaf on the small étale site at each
stage and at the colimit algebra. Both constructions use pullback along the
projection from the corresponding base-changed scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.AlgebraBaseChange

open AlgebraicGeometry.Scheme.AlgebraBaseChange

variable {I : Type u} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
variable (A : CommRingCat.{u}) (B : I ⥤ CommRingCat.{u})
variable (σ : (Functor.const I).obj A ⟶ B)
variable {X : Scheme.{u}} (f : X ⟶ Scheme.Spec.obj (op A))
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, HasSheafify (stage A B σ f i).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, HasWeakSheafify (stage A B σ f i).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ {S T : Scheme.{u}} (g : T ⟶ S),
    ((smallEtalePullback g).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology T.smallEtaleTopology).IsRightAdjoint]
variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})

/-- The inverse image of `F` on the base change at a stage algebra. -/
def stageSheaf (i : I) :
    Sheaf (stage A B σ f i).smallEtaleTopology AddCommGrpCat.{u} :=
  ((smallEtalePullback (projection A B σ f i)).sheafPullback AddCommGrpCat.{u}
      X.smallEtaleTopology (stage A B σ f i).smallEtaleTopology).obj F

variable [HasColimit B]
variable [HasSheafify (limit A B σ f).smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify (limit A B σ f).smallEtaleTopology AddCommGrpCat.{u}]

/-- The inverse image of `F` on the colimit base change. -/
def limitSheaf :
    Sheaf (limit A B σ f).smallEtaleTopology AddCommGrpCat.{u} :=
  ((smallEtalePullback (limitProjection A B σ f)).sheafPullback AddCommGrpCat.{u}
      X.smallEtaleTopology (limit A B σ f).smallEtaleTopology).obj F

end AlgebraicGeometry.Scheme.Etale.AlgebraBaseChange

end
