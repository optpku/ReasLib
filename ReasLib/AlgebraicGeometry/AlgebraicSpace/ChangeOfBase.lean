/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.Functor.KanExtension.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints

/-!
# Extension of the base of algebraic spaces

For a morphism `g : S ⟶ S'`, extend a functor of points by taking the coproduct
over lifts of each test scheme's structure morphism through `g`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite TypeCat

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

private instance etaleOverIsMultiplicative {S : Scheme.{u}} :
    ((MorphismProperty.over (@Etale)) : MorphismProperty (Over S)).IsMultiplicative where
  id_mem T := by
    change Etale (𝟙 T.left)
    infer_instance
  comp_mem f g hf hg := by
    change Etale f.left at hf
    change Etale g.left at hg
    change Etale (f.left ≫ g.left)
    exact @Etale.etale_comp _ _ f.left _ g.left hf hg

private instance etaleOverRespectsIso {S : Scheme.{u}} :
    ((MorphismProperty.over (@Etale)) : MorphismProperty (Over S)).RespectsIso := by
  refine @MorphismProperty.respectsIso_of_isStableUnderComposition (Over S) _ _
    (etaleOverIsMultiplicative (S := S)).toIsStableUnderComposition ?_
  intro T U f hf
  letI : IsIso f := hf
  letI : IsIso f.left := inferInstanceAs (IsIso ((Over.forget S).map f))
  change Etale f.left
  infer_instance

/-- A morphism of schemes over `S'` induces a morphism over `S` after choosing
a lift of its target's structure morphism through `g : S ⟶ S'`. -/
def restrictIndex {S S' : Scheme.{u}} {T' T'' : Over S'} {g : S ⟶ S'}
    (f : T'' ⟶ T') (φ : T' ⟶ Over.mk g) :
    Over.mk (f ≫ φ).left ⟶ Over.mk φ.left :=
  Over.homMk f.left

/-- A section of a supplied pullback square of types, using its actual limiting lift. -/
def pullbackPoint {P X Y Z : Type u} {l : P ⟶ X} {r : P ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (h : IsPullback l r f g)
    (x : X) (y : Y) (w : f x = g y) : P :=
  (PullbackCone.IsLimit.equivPullbackObj h.isLimit).symm ⟨⟨x, y⟩, w⟩

/-- The original atlas scheme is viewed over the new base. -/
private def extendBaseAtlas {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S) :
    Over S' :=
  (Over.map g).obj F.atlas.choose

/-- Restriction of presheaves along `j = Over.map g` is precomposition with `(Over.map g).op`. -/
abbrev baseChangePresheaf {S S' : Scheme.{u}} (g : S ⟶ S')
    (F' : (Over S')ᵒᵖ ⥤ Type u) : (Over S)ᵒᵖ ⥤ Type u :=
  (Over.map g).op ⋙ F'

/-- A restricted test section is an original section on the same scheme viewed over the old base. -/
private def baseChangeTestSection {S S' : Scheme.{u}} (g : S ⟶ S')
    {G : (Over S')ᵒᵖ ⥤ Type u} {T : Over S}
    (α : yoneda.obj T ⟶ baseChangePresheaf g G) :
    yoneda.obj ((Over.map g).obj T) ⟶ G :=
  let testSection : (baseChangePresheaf g G).obj (op T) := yonedaEquiv α
  yonedaEquiv.symm testSection

/-- Rebase the original representing scheme using its actual projection to the given test scheme. -/
private def baseChangePullback {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S')ᵒᵖ ⥤ Type u} {η : F ⟶ G} (hη : yoneda.relativelyRepresentable η)
    {T : Over S} (α : yoneda.obj T ⟶ baseChangePresheaf g G) : Over S :=
  Over.mk ((hη.snd (baseChangeTestSection g α)).left ≫ T.hom)

/-- The rebased second projection has exactly the original representing scheme morphism. -/
private def baseChangePullbackSnd {S S' : Scheme.{u}} (g : S ⟶ S')
    {F G : (Over S')ᵒᵖ ⥤ Type u} {η : F ⟶ G} (hη : yoneda.relativelyRepresentable η)
    {T : Over S} (α : yoneda.obj T ⟶ baseChangePresheaf g G) :
    baseChangePullback g hη α ⟶ T :=
  Over.homMk (hη.snd (baseChangeTestSection g α)).left rfl

/-- The new atlas scheme is the actual native scheme pullback of the original atlas. -/
private def baseChangeAtlas {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S') : Over S :=
  (Over.pullback g).obj F.atlas.choose

/-- The original pair of sections on the test scheme viewed over the old base. -/
private def baseChangeDiagonalPair {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S')
    {T : Over S} (α : yoneda.obj T ⟶ baseChangePresheaf g F.functorOfPoints ⨯
      baseChangePresheaf g F.functorOfPoints) :
    yoneda.obj ((Over.map g).obj T) ⟶ F.functorOfPoints ⨯ F.functorOfPoints := by
  let x : (baseChangePresheaf g F.functorOfPoints).obj (op T) := yonedaEquiv (α ≫ prod.fst)
  let y : (baseChangePresheaf g F.functorOfPoints).obj (op T) := yonedaEquiv (α ≫ prod.snd)
  exact prod.lift (yonedaEquiv.symm x) (yonedaEquiv.symm y)

/-- The restricted pair uses its actual product section, with no chosen product-comparison witness. -/
private def baseChangeDiagonalTest {S S' : Scheme.{u}} (g : S ⟶ S') (F : AlgebraicSpace S')
    {T : Over S} (α : yoneda.obj T ⟶ baseChangePresheaf g F.functorOfPoints ⨯
      baseChangePresheaf g F.functorOfPoints) :
    yoneda.obj T ⟶ baseChangePresheaf g (F.functorOfPoints ⨯ F.functorOfPoints) := by
  let x : (F.functorOfPoints ⨯ F.functorOfPoints).obj (op ((Over.map g).obj T)) :=
    yonedaEquiv (baseChangeDiagonalPair g F α)
  exact yonedaEquiv.symm x

end AlgebraicGeometry.AlgebraicSpace
