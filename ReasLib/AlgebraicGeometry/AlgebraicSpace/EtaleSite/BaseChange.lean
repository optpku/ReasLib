/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.MorphismProperty.Representable.PullbackDiagonal

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.Whiskering
public import ReasLib.CategoryTheory.ObjectProperty.FullSubcategory.Restriction
public import ReasLib.CategoryTheory.Sites.Pullback.SheafCompose
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous.SheafCompose
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.FMap
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Spaces

/-!
# Geometric base change on étale sites

Pulling back a scheme étale over the target gives an algebraic space étale over the source.
This construction is functorial and continuous.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- Functor-of-points pullbacks exist in the presheaf category on schemes over `S`. -/
instance : HasPullbacks ((Over S)ᵒᵖ ⥤ Type u) := inferInstance

/-- A morphism of algebraic spaces, viewed as a natural transformation of functors of points. -/
def homFunctor {X Y : AlgebraicSpace S} (f : X ⟶ Y) :
    X.functorOfPoints ⟶ Y.functorOfPoints :=
  f

/-- The functor of points of the fibre product of `X` with a scheme étale over `Y`. -/
def etaleBaseChangeFunctorOfPoints {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (V : smallEtaleSite Y) : (Over S)ᵒᵖ ⥤ Type u :=
  pullback (homFunctor f) (homFunctor V.hom)

/-- The scheme atlas obtained by pulling the chosen source atlas back along an étale target chart. -/
abbrev etaleBaseChangeAtlasScheme {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (V : smallEtaleSite Y) : Over S :=
  (Functor.relativelyRepresentable.of_diag Y.representableDiagonal (homFunctor V.hom)).pullback
    (X.atlas.choose_spec.choose ≫ homFunctor f)

set_option backward.isDefEq.respectTransparency false in
/-- Pull the stored source atlas back along the represented target chart. -/
def etaleBaseChangeAtlasMap {X Y : AlgebraicSpace S} (f : X ⟶ Y) (V : smallEtaleSite Y) :
    yoneda.obj (etaleBaseChangeAtlasScheme f V) ⟶ etaleBaseChangeFunctorOfPoints f V := by
  let p : yoneda.obj X.atlas.choose ⟶ X.functorOfPoints := X.atlas.choose_spec.choose
  let r := Functor.relativelyRepresentable.of_diag Y.representableDiagonal (homFunctor V.hom)
  change yoneda.obj (r.pullback (p ≫ homFunctor f)) ⟶ etaleBaseChangeFunctorOfPoints f V
  exact (IsPullback.of_hasPullback (homFunctor f) (homFunctor V.hom)).flip.lift
    (r.fst (p ≫ homFunctor f)) (yoneda.map (r.snd (p ≫ homFunctor f)) ≫ p)
    ((r.w (p ≫ homFunctor f)).trans (Category.assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The atlas square is the actual base change of the source atlas. -/
theorem etaleBaseChangeAtlas_isPullback {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (V : smallEtaleSite Y) :
    let p := X.atlas.choose_spec.choose
    let r := Functor.relativelyRepresentable.of_diag Y.representableDiagonal (homFunctor V.hom)
    IsPullback (etaleBaseChangeAtlasMap f V) (yoneda.map (r.snd (p ≫ homFunctor f)))
      (Limits.pullback.fst (homFunctor f) (homFunctor V.hom)) p := by
  dsimp only [etaleBaseChangeAtlasMap]
  exact IsPullback.of_right'
    ((Functor.relativelyRepresentable.of_diag Y.representableDiagonal (homFunctor V.hom)).isPullback
      (X.atlas.choose_spec.choose ≫ homFunctor f))
    (IsPullback.of_hasPullback (homFunctor f) (homFunctor V.hom)).flip

/-- The specified atlas map is representably étale by base change of the input atlas. -/
theorem etaleBaseChangeAtlas_etale {X Y : AlgebraicSpace S} (f : X ⟶ Y)
    (V : smallEtaleSite Y) :
    (MorphismProperty.over (@AlgebraicGeometry.Etale)).presheaf (etaleBaseChangeAtlasMap f V) := by
  -- Local instance justification (proof-local temporary data): apply relative base-change stability to the atlas pullback square in this proof.
  letI := MorphismProperty.relative_isStableUnderBaseChange
    (F := yoneda) (MorphismProperty.over (X := S)
      (@AlgebraicGeometry.Etale : MorphismProperty Scheme.{u}))
  exact MorphismProperty.of_isPullback (etaleBaseChangeAtlas_isPullback f V).flip
    X.atlas.choose_spec.choose_spec.1

/-- The first projection of the functor-of-points fibre product. -/
def etaleBaseChangeFst {X Y : AlgebraicSpace S} (f : X ⟶ Y) (V : smallEtaleSite Y) :
    etaleBaseChangeFunctorOfPoints f V ⟶ X.functorOfPoints :=
  pullback.fst (homFunctor f) (homFunctor V.hom)

/-- The second projection of the functor-of-points fibre product. -/
def etaleBaseChangeSndNat {X Y : AlgebraicSpace S} (f : X ⟶ Y) (V : smallEtaleSite Y) :
    etaleBaseChangeFunctorOfPoints f V ⟶ (ofOver V.left).functorOfPoints :=
  pullback.snd (homFunctor f) (homFunctor V.hom)

/-- The functor-of-points map `X ×_Y V' ⟶ X ×_Y V` induced by a morphism `V' ⟶ V`. -/
def etaleBaseChangeMapNat {X Y : AlgebraicSpace S} (f : X ⟶ Y) {V V' : smallEtaleSite Y}
    (h : V' ⟶ V) :
    etaleBaseChangeFunctorOfPoints f V' ⟶ etaleBaseChangeFunctorOfPoints f V :=
  pullback.map (homFunctor f) (homFunctor V'.hom) (homFunctor f) (homFunctor V.hom)
    (𝟙 X.functorOfPoints) (homFunctor (ofOverMap h.left)) (𝟙 Y.functorOfPoints)
    (by simp only [Category.comp_id, Category.id_comp]) (by
      have hw := h.w
      change ofOverMap h.left ≫ V.hom = V'.hom ≫ 𝟙 _ at hw
      exact hw.symm)

end AlgebraicGeometry.AlgebraicSpace
