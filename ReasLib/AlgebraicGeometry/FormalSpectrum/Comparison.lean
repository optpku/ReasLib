/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Over
public import ReasLib.AlgebraicGeometry.FormalSpectrum.QuotientDiagram
public import Mathlib.RingTheory.LocalRing.Defs

/-!
# Comparison from Spf to Spec

The canonical morphism `Spf(A) ⟶ Spec(A)` of sheaves over `S` is the colimit
of the sheafified Yoneda images of the affine stages `Spec(A ⧸ I) ⟶ Spec(A)`.
Precomposition yields the natural map on morphisms into an `S`-scheme.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.AffineFormalAlgebraicSpace

/-- The morphism of schemes over `S` from the affine stage `Spec(A ⧸ I)` to
`Spec(A)`. -/
def stageToSpec {A : Type u} [CommRing A] [TopologicalSpace A] {S : Scheme.{u}}
    (structureHom : Spec (.of A) ⟶ S) (I : WeakIdealOfDefinition A) :
    stage A structureHom I ⟶ Over.mk structureHom :=
  Over.homMk (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I.ideal))) rfl

end AlgebraicGeometry.AffineFormalAlgebraicSpace
