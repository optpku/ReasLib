/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.CommGrp_

/-!
# The additive group structure on affine space

Affine space over a scheme is a commutative group object under coordinatewise addition.
This module gives the structure maps explicitly and records their compatibility with base change.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory
open scoped AlgebraicGeometry CategoryTheory.MonObj

namespace AlgebraicGeometry.AffineSpace

universe u

/-- The underlying scheme map of the zero section of affine space. -/
def zeroLeft (n : Type u) (S : Scheme.{u}) :
    (𝟙_ (Over S)).left ⟶ 𝔸(n; S) :=
  homOfVector (𝟙 S) (fun _ ↦ 0)

/-- The underlying scheme map which adds the coordinates of two points of affine space. -/
def addLeft (n : Type u) (S : Scheme.{u}) :
    (Scheme.asOver (𝔸(n; S)) S ⊗ Scheme.asOver (𝔸(n; S)) S).left ⟶ 𝔸(n; S) :=
  homOfVector (Scheme.asOver (𝔸(n; S)) S ⊗ Scheme.asOver (𝔸(n; S)) S).hom
    (fun i ↦
      (fst (Scheme.asOver (𝔸(n; S)) S) (Scheme.asOver (𝔸(n; S)) S)).left.appTop
          (coord S i) +
        (snd (Scheme.asOver (𝔸(n; S)) S) (Scheme.asOver (𝔸(n; S)) S)).left.appTop
          (coord S i))

/-- The underlying scheme map which negates every coordinate of affine space. -/
def negLeft (n : Type u) (S : Scheme.{u}) : 𝔸(n; S) ⟶ 𝔸(n; S) :=
  homOfVector (𝔸(n; S) ↘ S) (fun i ↦ -(coord S i))

/-- The pullback square for affine space gives the comparison over the new base. -/
def baseChangeSchemeIso (n : Type u) {S T : Scheme.{u}} (f : S ⟶ T) :
    Scheme.asOver (𝔸(n; S)) S ≅
      Scheme.asOver (pullback (𝔸(n; T) ↘ T) f) S :=
  Over.isoMk (isPullback_map (n := n) f).isoPullback
    (isPullback_map (n := n) f).isoPullback_hom_snd

end AlgebraicGeometry.AffineSpace
