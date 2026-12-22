/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.EffectiveEpi.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.CategoryTheory.Yoneda
public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.StructureSheaf
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.GlobalSections.ToSpec
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.Relocalization

/-!
# Big étale ringed site of an algebraic space

The structure sheaf `𝒪` on `(Spaces/X)_étale` is the global-sections sheaf
`U ↦ Γ(U, 𝒪_U)`, not `π_X⁻¹ 𝒪_X`. Restriction is the equalizer-lift of the
scheme-level map on the chosen atlas.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open CategoryTheory.EffectiveEpi

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Etale.Atlas

variable {S : Scheme.{u}}

/-- Recover a morphism of schemes over `S` from a morphism of the associated algebraic spaces. -/
private def ofOverHomPreimage {U V : Over S} (φ : ofOver U ⟶ ofOver V) : U ⟶ V :=
  Yoneda.fullyFaithful.preimage (φ : yoneda.obj U ⟶ yoneda.obj V)

/-- The atlas of `ofOver T` as a morphism of schemes over `S`. -/
private def ofOverAtlas (T : Over S) : (chosenPresentation (ofOver T)).U ⟶ T :=
  ofOverHomPreimage (chosenPresentation (ofOver T)).atlas

/-- The atlas of `Y`, viewed as a morphism of sheaves into `X`. -/
private def atlasToX {X Y : AlgebraicSpace S} (f : Y ⟶ X) :
    yoneda.obj (chosenPresentation Y).U ⟶ X.functorOfPoints :=
  (chosenPresentation Y).atlas ≫ f

/-- `atlasToX f` is the chosen atlas of `Y` composed with `f`. -/
private theorem atlasToX_eq {X Y : AlgebraicSpace S} (f : Y ⟶ X) :
    atlasToX f = (chosenPresentation Y).atlas ≫ f :=
  rfl

/-- The fibre product of the chosen atlas of `Y` with the chosen atlas of `X`. -/
private def atlasPullback {X Y : AlgebraicSpace S} (f : Y ⟶ X) : Over S :=
  (chosenPresentation X).atlas_etale.rep.pullback (atlasToX f)

/-- Projection from the atlas fibre product to the chosen atlas of `Y`. -/
private def atlasPullbackToY {X Y : AlgebraicSpace S} (f : Y ⟶ X) :
    atlasPullback f ⟶ (chosenPresentation Y).U :=
  (chosenPresentation X).atlas_etale.rep.snd (atlasToX f)

/-- Projection from the atlas fibre product to the chosen atlas of `X`. -/
private def atlasPullbackToX {X Y : AlgebraicSpace S} (f : Y ⟶ X) :
    atlasPullback f ⟶ (chosenPresentation X).U :=
  (chosenPresentation X).atlas_etale.rep.fst' (atlasToX f)

/-- The underlying scheme morphism of `atlasPullbackToY f`. -/
private def atlasPullbackToYScheme {X Y : AlgebraicSpace S} (f : Y ⟶ X) :
    (atlasPullback f).left ⟶ (chosenPresentation Y).U.left :=
  (atlasPullbackToY f).left

/-- The underlying scheme morphism of `atlasPullbackToX f`. -/
private def atlasPullbackToXScheme {X Y : AlgebraicSpace S} (f : Y ⟶ X) :
    (atlasPullback f).left ⟶ (chosenPresentation X).U.left :=
  (atlasPullbackToX f).left

/-- `atlasPullbackToYScheme f` is étale. -/
private instance atlasPullbackToYScheme_etale {X Y : AlgebraicSpace S} (f : Y ⟶ X) :
    _root_.AlgebraicGeometry.Etale (atlasPullbackToYScheme f) :=
  (chosenPresentation X).atlas_etale.property_snd (atlasToX f)

/-- The scheme morphism from the atlas fibre product to `Spec Γ(X, 𝒪_X)`. -/
private def atlasPullbackToSpecGamma {X Y : AlgebraicSpace S} (f : Y ⟶ X) :
    (atlasPullback f).left ⟶ Spec (globalSectionsRing X) :=
  atlasPullbackToXScheme f ≫ atlasToSpec_scheme X

/-- `atlasPullbackToSpecGamma f` is `atlasPullbackToX f` followed by `atlasToSpec_scheme X`. -/
private theorem atlasPullbackToSpecGamma_eq {X Y : AlgebraicSpace S} (f : Y ⟶ X) :
    atlasPullbackToSpecGamma f =
      (atlasPullbackToX f).left ≫ atlasToSpec_scheme X :=
  rfl

end AlgebraicGeometry.AlgebraicSpace.Etale.Atlas

end

end
