/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Ph.EtaleComparison
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.InverseImage.Exact
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.SmallToBig.FppfPushforward
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
public import ReasLib.CategoryTheory.Sites.Over.Derived
public import ReasLib.CategoryTheory.Sites.TopologyComparison.HigherDirectImage

/-!
# Abelian small-étale to ph comparison

The composite small-to-ph inverse image and its inverse-image squares, together with
comparison-unit invertibility, higher-direct-image vanishing, and proper direct-image
comparison for locally torsion abelian sheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.GrothendieckTopology
open AlgebraicGeometry AlgebraicGeometry.Scheme
open AlgebraicGeometry.Scheme.Etale.SmallToBig

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PhComparison

/-- Slice morphisms in `Over S` admit ordinary pullbacks. -/
instance over_hasPullbacksAlong {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    HasPullbacksAlong f :=
  fun {_} _ => inferInstance

/-- Schemes have ordinary pullbacks along every morphism. -/
instance scheme_hasPullbacksAlong {X Y : Scheme.{u}} (f : X ⟶ Y) :
    HasPullbacksAlong f :=
  fun {_} _ => inferInstance

/-- Direct image of abelian small-étale sheaves along a morphism of schemes. -/
abbrev smallPushforwardAb {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1} ⥤
      Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1} :=
  (smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
    Y.smallEtaleTopology X.smallEtaleTopology

/-- `smallPushforwardAb` is sheaf pushforward along `smallEtalePullback`. -/
theorem smallPushforwardAb_eq {X Y : Scheme.{u}} (f : X ⟶ Y) :
    smallPushforwardAb f =
      (smallEtalePullback f).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
        Y.smallEtaleTopology X.smallEtaleTopology := rfl

/-- Site-level identification of the two paths around the small-étale / iterated-étale square. -/
def smallEtalePiSiteIso {S : Scheme.{u}} {X Y : Over S} (f : X ⟶ Y) :
    smallEtalePullback f.left ⋙ piSiteFunctor X ≅
      piSiteFunctor Y ⋙ Over.pullback f :=
  (Functor.associator (smallEtalePullback f.left)
      (relocalizationFunctor (𝟙 X.left)) X.iteratedSliceBackward).symm ≪≫
    Functor.isoWhiskerRight (AlgebraicGeometry.Scheme.Etale.SmallToBig.fppfSmallRelocalizationSiteIso f.left)
      X.iteratedSliceBackward ≪≫
    Functor.associator (relocalizationFunctor (𝟙 Y.left))
      (Over.pullback f.left) X.iteratedSliceBackward ≪≫
    Functor.isoWhiskerLeft (relocalizationFunctor (𝟙 Y.left))
      (conjugateIsoEquiv
        ((Over.iteratedSliceEquiv X).toAdjunction.comp (Over.mapPullbackAdj f.left))
        ((Over.mapPullbackAdj f).comp (Over.iteratedSliceEquiv Y).toAdjunction)
        (Over.iteratedSliceForwardNaturalityIso f).symm) ≪≫
    (Functor.associator (relocalizationFunctor (𝟙 Y.left))
      Y.iteratedSliceBackward (Over.pullback f)).symm

end AlgebraicGeometry.Scheme.PhComparison

end

end
