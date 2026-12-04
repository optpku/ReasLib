/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.AlgebraBaseChange
public import ReasLib.CategoryTheory.Sites.Cohomology.Map

/-!
# Étale cohomology and base change along algebras

This module re-exports pullback of abelian étale sheaves to schemes obtained by
base change along a diagram of algebras, both at individual stages and at the
colimit algebra. It also exports the maps on objectwise sheaf cohomology induced
by morphisms of abelian sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Etale.AlgebraBaseChange

open AlgebraicGeometry.Scheme.AlgebraBaseChange

variable {I : Type u} [Preorder I] [Nonempty I]
variable (A : CommRingCat.{u}) (B : I ⥤ CommRingCat.{u})
variable (σ : (Functor.const I).obj A ⟶ B)
variable {X : Scheme.{u}} (f : X ⟶ Scheme.Spec.obj (op A))
variable [HasSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify X.smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, HasSheafify (stage A B σ f i).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, HasWeakSheafify (stage A B σ f i).smallEtaleTopology AddCommGrpCat.{u}]
variable [∀ i : I, HasExt.{u} (Sheaf (stage A B σ f i).smallEtaleTopology AddCommGrpCat.{u})]
variable [HasColimit B]
variable [HasSheafify (limit A B σ f).smallEtaleTopology AddCommGrpCat.{u}]
variable [HasWeakSheafify (limit A B σ f).smallEtaleTopology AddCommGrpCat.{u}]
variable [HasExt.{u} (Sheaf (limit A B σ f).smallEtaleTopology AddCommGrpCat.{u})]
variable [∀ {S T : Scheme.{u}} (g : T ⟶ S),
    ((smallEtalePullback g).sheafPushforwardContinuous AddCommGrpCat.{u}
      S.smallEtaleTopology T.smallEtaleTopology).IsRightAdjoint]
variable (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
variable (p : ℕ)

section

variable [IsDirected I (· ≤ ·)]

end

end AlgebraicGeometry.Scheme.Etale.AlgebraBaseChange

end
