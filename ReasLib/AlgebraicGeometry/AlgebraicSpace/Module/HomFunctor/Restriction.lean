/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HomFunctor

/-!
# Restriction of base-changed module morphisms

Morphisms of algebraic spaces over a fixed base induce restriction of module
morphisms on every test scheme, compatibly with identities and composition.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite

noncomputable section

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X B : AlgebraicSpace S}

/-- The canonical map `X'_T ⟶ X_T` induced by `φ : X' ⟶ X`. -/
def restrictSpaceMap (f : X ⟶ B) {X' : AlgebraicSpace S} (φ : X' ⟶ X)
    (σ : SchemeOver B) :
    baseChangeSpace (φ ≫ f) σ.hom ⟶ baseChangeSpace f σ.hom :=
  Limits.pullback.lift
    (baseChangeProj (φ ≫ f) σ.hom ≫ φ)
    (Limits.pullback.snd (φ ≫ f) σ.hom)
    ((Category.assoc (baseChangeProj (φ ≫ f) σ.hom) φ f).trans
      (Limits.pullback.condition :
        Limits.pullback.fst (φ ≫ f) σ.hom ≫ (φ ≫ f) =
          Limits.pullback.snd (φ ≫ f) σ.hom ≫ σ.hom))

/-- `restrictSpaceMap` commutes with the projections to `X`. -/
theorem restrictSpaceMap_comp_proj (f : X ⟶ B) {X' : AlgebraicSpace S} (φ : X' ⟶ X)
    (σ : SchemeOver B) :
    restrictSpaceMap f φ σ ≫ baseChangeProj f σ.hom =
      baseChangeProj (φ ≫ f) σ.hom ≫ φ :=
  Limits.pullback.lift_fst
    (baseChangeProj (φ ≫ f) σ.hom ≫ φ)
    (Limits.pullback.snd (φ ≫ f) σ.hom)
    ((Category.assoc (baseChangeProj (φ ≫ f) σ.hom) φ f).trans
      (Limits.pullback.condition :
        Limits.pullback.fst (φ ≫ f) σ.hom ≫ (φ ≫ f) =
          Limits.pullback.snd (φ ≫ f) σ.hom ≫ σ.hom))

end AlgebraicGeometry.AlgebraicSpace.Modules
