/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidScheme.Morphism.ReducedImageClosure

/-!
# Reduced relation closures of groupoid schemes

This module defines the outer-pair map on composable pairs in the reduced closure of the
canonical relation of a groupoid scheme and records its set-theoretic stability over a field.
-/

@[expose] public section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The outer-pair morphism on composable pairs in the reduced closure of the image of
the canonical `(t, s)` morphism of a groupoid scheme. -/
noncomputable def reducedRelationClosureComposition {S : Scheme.{u}} (G : GroupoidScheme S) :
    let i := Scheme.Hom.reducedImageClosureιOver G.toPreRelation.hom
    Limits.pullback (i ≫ prod.snd) (i ≫ prod.fst) ⟶ G.U ⨯ G.U :=
  let i := Scheme.Hom.reducedImageClosureιOver G.toPreRelation.hom
  prod.lift
    (Limits.pullback.fst (i ≫ prod.snd) (i ≫ prod.fst) ≫ i ≫ prod.fst)
    (Limits.pullback.snd (i ≫ prod.snd) (i ≫ prod.fst) ≫ i ≫ prod.snd)

end AlgebraicGeometry.GroupoidScheme
