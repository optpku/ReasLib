/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Sites.Pretopology
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Over
public import Mathlib.CategoryTheory.Limits.Preserves.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Products
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.Topology.Clopen
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Atlas.Input
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints

/-!
# Coproducts of algebraic spaces

This module records that a small coproduct of algebraic spaces, formed as the coproduct in
fppf sheaves of their functors of points, is again an algebraic space. Mathlib sheafification of
`Type u`-valued presheaves on `Over S` lands in `Type (u + 1)`, so the sheaf coproduct is given
explicitly as a `Type u`-valued presheaf: a section over `T` is a pairwise disjoint, jointly
covering family of open-and-closed subschemes of `T`, indexed by all of `Shrink I` (including
empty pieces), together with a section of the corresponding summand on each piece.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite Classical

noncomputable section

universe u v

namespace AlgebraicGeometry.AlgebraicSpace

/-- The empty open subscheme of a scheme is an empty scheme. -/
instance instIsEmptyBotOpen {X : Scheme.{u}} : IsEmpty (⊥ : X.Opens).toScheme :=
  inferInstanceAs (IsEmpty (∅ : Set X))

/-- The empty open of a test scheme over `S` is an empty object of `Over S`. -/
instance instIsEmptyBotOpenOver {S : Scheme.{u}} (T : Over S) :
    IsEmpty (Over.mk ((⊥ : T.left.Opens).ι ≫ T.hom)).left :=
  inferInstanceAs (IsEmpty (⊥ : T.left.Opens).toScheme)

/-- The unique section of an algebraic space over an empty scheme over `S`. -/
def emptySection {S : Scheme.{u}} (F : AlgebraicSpace S) (T : Over S) [IsEmpty T.left] :
    F.functorOfPoints.obj (op T) :=
  (Types.isTerminalEquivUnique _
      (Sheaf.isTerminalOfBotCover { obj := F.functorOfPoints, property := F.isSheaf } T
        ((Scheme.fppfTopology.mem_over_iff (⊥ : Sieve T)).mpr
          ((Sieve.overEquiv T).map_bot.symm ▸
            (Scheme.bot_mem_grothendieckTopology T.left :
              ⊥ ∈ Scheme.fppfTopology T.left))))).default

/-- A section of the sheaf coproduct of a small family of algebraic spaces over a test scheme `T`:
a pairwise disjoint, jointly covering family of open-and-closed pieces of `T`, indexed by every
element of `Shrink I` (including empty pieces), together with a section of the corresponding
summand on each piece. Empty pieces carry the unique section of an fppf sheaf on the empty
scheme. -/
structure CoproductSection {S : Scheme.{u}} {I : Type v} [Small.{u} I]
    (F : I → AlgebraicSpace S) (T : Over S) where
  /-- The open-and-closed piece of `T` labelled by an index in `Shrink I`. -/
  piece : Shrink.{u} I → T.left.Opens
  /-- Each piece is clopen in `T`. -/
  isClopen : ∀ i, IsClopen (piece i : Set T.left)
  /-- Distinct pieces are disjoint. -/
  pairwiseDisjoint :
    ∀ i j, i ≠ j → Disjoint (piece i : Set T.left) (piece j)
  /-- The pieces jointly cover `T`. -/
  iSup_eq_top : (⨆ i, piece i) = ⊤
  /-- A section of the corresponding algebraic space over each piece, including empty pieces. -/
  summandSection : ∀ i,
    (F ((equivShrink.{u} I).symm i)).functorOfPoints.obj
      (op (Over.mk ((piece i).ι ≫ T.hom)))

/-- Comparison of the forgetful image of an `Over S` coproduct with the coproduct of the
underlying schemes. -/
def coproductForgetIso {S : Scheme.{u}} {I : Type v} [Small.{u} I] (U : I → Over S) :
    (∐ U).left ≅ ∐ fun j : I ↦ (U j).left :=
  preservesColimitIso (Over.forget S) (Discrete.functor U) ≪≫
    HasColimit.isoOfNatIso Discrete.natIsoFunctor

/-- The clopen image of the `i`-th scheme-coproduct summand, pulled back along the forgetful
comparison `(∐ U).left ≅ ∐ (U i).left`. -/
def CoproductSection.sigmaPiece {S : Scheme.{u}} {I : Type v} [Small.{u} I] (U : I → Over S)
    (i : I) : (∐ U).left.Opens :=
  let cover := sigmaOpenCover fun j : I ↦ (U j).left
  letI : IsOpenImmersion (cover.f i) := cover.map_prop i
  (coproductForgetIso U).hom ⁻¹ᵁ (cover.f i).opensRange

/-- The identification of the `i`-th clopen piece of `∐ U` with the scheme `U i`. -/
def CoproductSection.sigmaPieceHom {S : Scheme.{u}} {I : Type v} [Small.{u} I] (U : I → Over S)
    (i : I) :
    (Over.mk ((CoproductSection.sigmaPiece U i).ι ≫ (∐ U).hom)).left ⟶ (U i).left :=
  let cover := sigmaOpenCover fun j : I ↦ (U j).left
  let f := cover.f i
  letI : IsOpenImmersion f := cover.map_prop i
  (coproductForgetIso U).hom ∣_ f.opensRange ≫
    (IsOpenImmersion.isoOfRangeEq f f.opensRange.ι
      ((Scheme.Hom.coe_opensRange f).trans (Scheme.Opens.range_ι f.opensRange).symm)).inv

/-- The pointwise coproduct of the functors of points of a small family of algebraic spaces.
This is generally not an fppf sheaf; the sheaf coproduct is `coproductSheaf`. -/
def coproductPresheaf {S : Scheme.{u}} {I : Type v} [Small.{u} I] (F : I → AlgebraicSpace S) :
    (Over S)ᵒᵖ ⥤ Type u :=
  ∐ fun i ↦ (F i).functorOfPoints

end AlgebraicGeometry.AlgebraicSpace
