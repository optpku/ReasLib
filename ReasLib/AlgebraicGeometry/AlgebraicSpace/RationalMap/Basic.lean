/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ZariskiSite
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Rational maps of algebraic spaces

A partial map of algebraic spaces is a morphism defined on a dense open subspace.
A rational map is an equivalence class of partial maps, identified when they agree
on a further dense open.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MorphismProperty

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}}

/-- The fibre product of two morphisms of algebraic spaces, as an algebraic space, formed as
the pullback of their functors of points. -/
def domainInf {U V X : AlgebraicSpace S} (ι : U ⟶ X) (j : V ⟶ X) : AlgebraicSpace S :=
  ReasLibPullback.pullbackOver ι j X.isSheaf X.representableDiagonal

/-- The functor of points of `domainInf ι j` is the functor-category pullback of `ι` and `j`. -/
theorem domainInf_functorOfPoints {U V X : AlgebraicSpace S} (ι : U ⟶ X) (j : V ⟶ X) :
    (domainInf ι j).functorOfPoints =
      pullback (C := ((Over S)ᵒᵖ ⥤ Type u)) ι j :=
  rfl

/-- The first projection `U ×_X V ⟶ U`. -/
def domainInfFst {U V X : AlgebraicSpace S} (ι : U ⟶ X) (j : V ⟶ X) :
    domainInf ι j ⟶ U :=
  ReasLibPullback.pullbackOverFst ι j X.isSheaf X.representableDiagonal

/-- The second projection `U ×_X V ⟶ V`. -/
def domainInfSnd {U V X : AlgebraicSpace S} (ι : U ⟶ X) (j : V ⟶ X) :
    domainInf ι j ⟶ V :=
  ReasLibPullback.pullbackOverSnd ι j X.isSheaf X.representableDiagonal

/-- The structure morphism `U ×_X V ⟶ X`. -/
def domainInfHom {U V X : AlgebraicSpace S} (ι : U ⟶ X) (j : V ⟶ X) :
    domainInf ι j ⟶ X :=
  domainInfFst ι j ≫ ι

/-- The two projections of `domainInf` agree after composing to `X`. -/
theorem domainInf_condition {U V X : AlgebraicSpace S} (ι : U ⟶ X) (j : V ⟶ X) :
    domainInfFst ι j ≫ ι = domainInfSnd ι j ≫ j :=
  (ReasLibPullback.isPullback ι j).w

/-- The fibre product of two open immersions into `X` remains an open immersion into `X`. -/
instance instIsOpenImmersionDomainInfHom {U V X : AlgebraicSpace S} (ι : U ⟶ X) (j : V ⟶ X)
    [IsOpenImmersion ι] [IsOpenImmersion j] : IsOpenImmersion (domainInfHom ι j) := by
  letI : MorphismProperty.IsStableUnderComposition
      (MorphismProperty.over (@AlgebraicGeometry.IsOpenImmersion) :
        MorphismProperty (Over S)) :=
    ⟨fun f g hf hg ↦ MorphismProperty.comp_mem
      (@AlgebraicGeometry.IsOpenImmersion) f.left g.left hf hg⟩
  exact ⟨MorphismProperty.comp_mem
    (MorphismProperty.over (@AlgebraicGeometry.IsOpenImmersion)).presheaf
    (domainInfFst ι j) ι
    ((MorphismProperty.relative_isStableUnderBaseChange
      (MorphismProperty.over (@AlgebraicGeometry.IsOpenImmersion))).of_isPullback
      (ReasLibPullback.pullbackOver_isPullback ι j X.isSheaf X.representableDiagonal).flip
      (IsOpenImmersion.presheaf (f := j)))
    (IsOpenImmersion.presheaf (f := ι))⟩

/-- An open immersion `ι : U ⟶ X` of algebraic spaces is dense when every nonempty open
subspace of `X` meets `U`. -/
def IsDense {U X : AlgebraicSpace S} (ι : U ⟶ X) : Prop :=
  ∀ (V : smallZariskiSite X),
    Nonempty (Points V.left) → Nonempty (Points (domainInf ι V.hom))

/-- The fibre product of two open subspaces, as an object of the small Zariski site. -/
def domainInfSite {X : AlgebraicSpace S} (U V : smallZariskiSite X) : smallZariskiSite X :=
  MorphismProperty.Over.mk ⊤ (domainInfHom U.hom V.hom)
    (@instIsOpenImmersionDomainInfHom S U.left V.left X U.hom V.hom U.prop V.prop)

/-- The structure morphism of `domainInfSite U V` is the fibre-product projection to `X`. -/
theorem domainInfSite_hom {X : AlgebraicSpace S} (U V : smallZariskiSite X) :
    (domainInfSite U V).hom = domainInfHom U.hom V.hom :=
  rfl

/-- A partial map from `X` to `Y` is a morphism into `Y` defined on a dense open subspace of
`X`. -/
structure PartialMap (X Y : AlgebraicSpace S) where
  /-- The domain of definition, as an open subspace of `X`. -/
  domain : smallZariskiSite X
  /-- The domain is dense in `X`. -/
  dense_domain : IsDense domain.hom
  /-- The underlying morphism on the domain. -/
  hom : domain.left ⟶ Y

namespace PartialMap

/-- Restrict a partial map along a morphism of dense open subspaces of the domain. -/
def restrict {X Y : AlgebraicSpace S} (f : PartialMap X Y) {U : smallZariskiSite X}
    (ιU : U ⟶ f.domain) (hU : IsDense U.hom) : PartialMap X Y where
  domain := U
  dense_domain := hU
  hom := ιU.left ≫ f.hom

/-- The underlying morphism of a restriction is the composite with the subspace inclusion. -/
theorem restrict_hom {X Y : AlgebraicSpace S} (f : PartialMap X Y) {U : smallZariskiSite X}
    (ιU : U ⟶ f.domain) (hU : IsDense U.hom) :
    (f.restrict ιU hU).hom = ιU.left ≫ f.hom :=
  rfl

/-- Two partial maps are equivalent if they agree after restriction to some dense open subspace
contained in both domains. -/
def equiv {X Y : AlgebraicSpace S} (f g : PartialMap X Y) : Prop :=
  ∃ (W : smallZariskiSite X) (hW : IsDense W.hom) (hWl : W ⟶ f.domain) (hWr : W ⟶ g.domain),
    (f.restrict hWl hW).hom = (g.restrict hWr hW).hom

/-- Equivalence of partial maps is reflexive. -/
theorem equiv_refl {X Y : AlgebraicSpace S} (f : PartialMap X Y) : equiv f f :=
  ⟨f.domain, f.dense_domain, 𝟙 _, 𝟙 _, rfl⟩

end PartialMap

end AlgebraicGeometry.AlgebraicSpace
