/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Pullback
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-!
# Property (A) for morphisms of schemes

A morphism `X ⟶ Y` has Property (A) if, for every étale `U ⟶ X` and
point of `U`, some étale `V ⟶ Y` makes `X ×_Y V` a coproduct with a
summand admitting an `X`-morphism to `U` whose image contains the chosen
point. This file also defines direct image of abelian sheaves by
precomposition with base change on the small étale sites.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe u w

namespace AlgebraicGeometry

/-- A morphism has Property (A) when every small étale object admits the prescribed
binary coproduct decomposition after étale base change, together with a point above
each chosen point. -/
def hasPropertyA {X Y : Scheme.{u}} (f : X ⟶ Y) : Prop :=
  ∀ (U : X.Etale) (u : U.left),
    ∃ (V : Y.Etale) (W W' : Scheme.{u})
      (e : W ⨿ W' ≅ pullback f V.hom) (h : W ⟶ U.left),
        h ≫ U.hom = coprod.inl ≫ e.hom ≫ pullback.fst f V.hom ∧
        ∃ w : W, h.base w = u

/-- The additive sheaf direct image induced by pullback on the small étale sites. -/
abbrev smallAbelianPushforward {X Y : Scheme.{u}} (f : X ⟶ Y)
    [HasSheafify X.smallEtaleTopology AddCommGrpCat.{w}]
    [HasSheafify Y.smallEtaleTopology AddCommGrpCat.{w}]
    [∀ P : Y.Etaleᵒᵖ ⥤ AddCommGrpCat.{w},
      (Scheme.smallEtalePullback f).op.HasLeftKanExtension P] :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{w} ⥤
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{w} :=
  (Scheme.smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{w}
    Y.smallEtaleTopology X.smallEtaleTopology

namespace SmallAbelianPushforward

end SmallAbelianPushforward

end AlgebraicGeometry
