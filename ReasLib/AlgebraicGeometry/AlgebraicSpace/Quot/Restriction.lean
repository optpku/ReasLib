/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.FinitePresentation
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InverseImage
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Flat

/-!
# Flat restriction of quotient points

Quotient representatives and their kernel classes restrict along flat morphisms of total
spaces, and transport along isomorphisms of their source modules.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- The canonical map `X'_T ⟶ X_T` induced by `φ : X' ⟶ X`. -/
def restrictSpaceMap (f : X ⟶ B) {X' : AlgebraicSpace S} (φ : X' ⟶ X)
    (σ : SchemeOver B) : fiber (φ ≫ f) σ ⟶ fiber f σ :=
  pullback.lift (pullback.fst (φ ≫ f) σ.hom ≫ φ) (pullback.snd (φ ≫ f) σ.hom)
    ((Category.assoc (pullback.fst (φ ≫ f) σ.hom) φ f).trans
      (pullback.condition :
        pullback.fst (φ ≫ f) σ.hom ≫ φ ≫ f =
          pullback.snd (φ ≫ f) σ.hom ≫ σ.hom))

/-- `restrictSpaceMap` commutes with the projections to `X`. -/
theorem restrictSpaceMap_comp_proj (f : X ⟶ B) {X' : AlgebraicSpace S} (φ : X' ⟶ X)
    (σ : SchemeOver B) :
    restrictSpaceMap f φ σ ≫ pullback.fst f σ.hom =
      pullback.fst (φ ≫ f) σ.hom ≫ φ :=
  pullback.lift_fst (pullback.fst (φ ≫ f) σ.hom ≫ φ) (pullback.snd (φ ≫ f) σ.hom)
    ((Category.assoc (pullback.fst (φ ≫ f) σ.hom) φ f).trans
      (pullback.condition :
        pullback.fst (φ ≫ f) σ.hom ≫ φ ≫ f =
          pullback.snd (φ ≫ f) σ.hom ≫ σ.hom))

namespace Point

end Point

namespace FpPoint

end FpPoint

end AlgebraicGeometry.AlgebraicSpace.Quot
