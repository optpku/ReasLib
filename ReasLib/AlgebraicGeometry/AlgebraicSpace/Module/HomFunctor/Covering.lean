/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.HomFunctor
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.LocallyOfFinitePresentation

/-!
# Descent of module morphisms along fppf coverings

Restriction to a covering and refinements of its pairwise overlaps gives a
Čech parallel pair. For fppf coverings, its equalizer consists of the global
module morphisms on each test scheme.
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

/-- The canonical structure morphism `X_ijk ⟶ X` along `pr₀`. -/
def tripleToX {ι : Type v} {Xi : ι → AlgebraicSpace S} (fi : (i : ι) → Xi i ⟶ X)
    {κ : ι → ι → Type w} {Xijk : (i j : ι) → κ i j → AlgebraicSpace S}
    (g : (i j : ι) → (k : κ i j) → Xijk i j k ⟶ Limits.pullback (fi i) (fi j))
    (i j : ι) (k : κ i j) : Xijk i j k ⟶ X :=
  g i j k ≫ Limits.pullback.fst (fi i) (fi j) ≫ fi i

/-- The two composites `X_ijk ⟶ X_i ×_X X_j ⟶ X` agree. -/
private theorem tripleToX_snd_eq {ι : Type v} {Xi : ι → AlgebraicSpace S}
    (fi : (i : ι) → Xi i ⟶ X) {κ : ι → ι → Type w}
    {Xijk : (i j : ι) → κ i j → AlgebraicSpace S}
    (g : (i j : ι) → (k : κ i j) → Xijk i j k ⟶ Limits.pullback (fi i) (fi j))
    (i j : ι) (k : κ i j) :
    g i j k ≫ Limits.pullback.snd (fi i) (fi j) ≫ fi j =
      tripleToX fi g i j k :=
  (Category.assoc (g i j k) (Limits.pullback.snd (fi i) (fi j)) (fi j)).trans
    ((congrArg (fun p ↦ g i j k ≫ p)
        (Limits.pullback.condition :
            Limits.pullback.fst (fi i) (fi j) ≫ fi i =
              Limits.pullback.snd (fi i) (fi j) ≫ fi j).symm).trans
      (Category.assoc (g i j k) (Limits.pullback.fst (fi i) (fi j)) (fi i)).symm)

end AlgebraicGeometry.AlgebraicSpace.Modules
