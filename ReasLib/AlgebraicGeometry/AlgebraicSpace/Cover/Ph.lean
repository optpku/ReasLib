/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.Ph
public import ReasLib.CategoryTheory.Sites.Family.Covering
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback

/-!
# Ph covering families of algebraic spaces

A ph covering of an algebraic space is a pointwise locally-of-finite-type
indexed family such that every test morphism from an affine scheme admits a
standard ph covering refining the pullback family.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

/-- The morphism of algebraic spaces over `S` induced by a chart of a standard
ph covering of an affine scheme `Z` over `S`. -/
def ofStandardPhCoverMap {S : Scheme.{u}} {Z : Over S} [IsAffine Z.left]
    (Φ : StandardPhCovering Z.left) (j : Fin Φ.m) :
    ofOver (Over.mk (Φ.map j ≫ Z.hom)) ⟶ ofOver Z :=
  ofOverMap (Over.homMk (Φ.map j) rfl : Over.mk (Φ.map j ≫ Z.hom) ⟶ Z)

/-- A scheme-level standard ph covering of `Z`, viewed as a family of morphisms
of algebraic spaces over `ofOver Z`. -/
def ofStandardPhCover {S : Scheme.{u}} {Z : Over S} [IsAffine Z.left]
    (Φ : StandardPhCovering Z.left) :
    SemiRepresentableFamily.Over (ofOver Z) :=
  SemiRepresentableFamily.Over.ofArrows
    (fun j : Fin Φ.m ↦ ofOver (Over.mk (Φ.map j ≫ Z.hom)))
    (fun j : Fin Φ.m ↦ ofStandardPhCoverMap Φ j)

/-- The pullback family `{X_i ×_X U ⟶ U}` of an indexed family over `X` along a
morphism `h : ofOver Z ⟶ X`. -/
def phCoveringPullback {S : Scheme.{u}} {X : AlgebraicSpace S} {ι : Type v}
    (Xi : ι → AlgebraicSpace S) (f : ∀ i, Xi i ⟶ X) {Z : Over S}
    (h : ofOver Z ⟶ X) : SemiRepresentableFamily.Over (ofOver Z) :=
  SemiRepresentableFamily.Over.ofArrows
    (fun i ↦ overPullbackObj h (Over.mk (f i)))
    (fun i ↦ overPullbackSnd h (Over.mk (f i)))

/-- An indexed family of morphisms of algebraic spaces over `S` is a ph
covering when each morphism is locally of finite type and every test morphism
from an affine scheme admits a standard ph covering refining the pullback
family. -/
@[mk_iff]
class PhCovering {S : Scheme.{u}} {ι : Type v} {X : AlgebraicSpace S}
    (Xi : ι → AlgebraicSpace S) (f : ∀ i, Xi i ⟶ X) : Prop where
  /-- Every member of the family is locally of finite type. -/
  locallyOfFiniteType : ∀ i, LocallyOfFiniteType (f i)
  /-- Every morphism from an affine scheme to `X` admits a standard ph covering
  refining the pulled-back family `{X_i ×_X U ⟶ U}`. -/
  exists_standardRefinement :
    ∀ {Z : Over S} [IsAffine Z.left] (h : ofOver Z ⟶ X),
      ∃ Φ : StandardPhCovering Z.left,
        SemiRepresentableFamily.Over.Refines (ofStandardPhCover Φ)
          (phCoveringPullback Xi f h)

namespace PhCovering

/-- Every member of a ph covering family is locally of finite type. -/
instance instLocallyOfFiniteType {S : Scheme.{u}} {ι : Type v}
    {X : AlgebraicSpace S} {Xi : ι → AlgebraicSpace S} {f : ∀ i, Xi i ⟶ X}
    [PhCovering Xi f] (i : ι) : LocallyOfFiniteType (f i) :=
  ‹PhCovering Xi f›.locallyOfFiniteType i

end PhCovering

end AlgebraicGeometry.AlgebraicSpace
