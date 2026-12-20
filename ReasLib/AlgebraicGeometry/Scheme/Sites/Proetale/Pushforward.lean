/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Proetale.Abelian
public import ReasLib.CategoryTheory.Sites.Over.Adjunction

/-!
# Abelian small and big pro-étale pushforwards

Direct image of abelian sheaves along a morphism of schemes, on the small
pro-étale site and on the big slice site, together with the cartesian
small-to-big comparison.
-/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme
open CategoryTheory CategoryTheory.Limits
open Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ProEt

variable {S T : Scheme.{u}} (f : T ⟶ S)

variable {S' T' : Scheme.{u}} (g : S' ⟶ S) (f' : T' ⟶ S') (g' : T' ⟶ T)
variable (sq : IsPullback g' f' f g)

/-- Relocalization followed by big-slice pullback is continuous for the mixed
small-to-big pro-étale topologies. -/
instance relocalizationCompPullback_isContinuous [HasPullbacksAlong f] :
    Functor.IsContinuous (SmallToBig.relocalizationFunctor g ⋙ Over.pullback f)
      (topology S') (proetaleTopology.over T) :=
  Functor.isContinuous_comp (SmallToBig.relocalizationFunctor g) (Over.pullback f)
    (topology S') (proetaleTopology.over S) (proetaleTopology.over T)

/-- Objectwise cartesian identification `U ×_{S'} T' ≅ U ×_S T` in the big
pro-étale slice over `T`. -/
private def pullbackRelocalizationIsoApp [HasPullbacksAlong f] (U : S'.ProEt) :
    (smallProetalePullback f' ⋙ SmallToBig.relocalizationFunctor g').obj U ≅
      (SmallToBig.relocalizationFunctor g ⋙ Over.pullback f).obj U :=
  let inner : IsPullback
      (pullback.snd U.hom f') (pullback.fst U.hom f') f' U.hom :=
    (IsPullback.of_hasPullback U.hom f').flip
  let outer : IsPullback
      (pullback.snd U.hom f' ≫ g') (pullback.fst U.hom f') f (U.hom ≫ g) :=
    inner.paste_horiz sq
  let chosen : IsPullback
      (pullback.snd (U.hom ≫ g) f) (pullback.fst (U.hom ≫ g) f) f (U.hom ≫ g) :=
    (IsPullback.of_hasPullback (U.hom ≫ g) f).flip
  Over.isoMk (outer.isoIsPullback T U.left chosen)
    (outer.isoIsPullback_hom_fst T U.left chosen)

end AlgebraicGeometry.Scheme.ProEt
