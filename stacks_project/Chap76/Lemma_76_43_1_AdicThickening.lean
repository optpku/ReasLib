/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Data.PNat.Basic
public import stacks_project.Chap30.Lemma_30_28_1_AdicThickening
public import stacks_project.Chap65.Lemma_65_7_3_Pullback
public import stacks_project.Chap66.Definition_66_4_1_Points
public import stacks_project.Chap67.Lemma_67_24_2_FieldPoints

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.AdicThickening

/-!
# Adic thickenings of an algebraic space over an affine base

The canonical adic objects, maps, and their specifications are available from
the shared mathematical owner.
-/

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.AlgebraicSpace.AdicThickening

#check (AlgebraicGeometry.AlgebraicSpace.AdicThickening.spec :
    ∀ {A : Type u} [CommRing A] (I : Ideal A) (n : ℕ+),
      AlgebraicSpace (Spec (CommRingCat.of A)))

#check (AlgebraicGeometry.AlgebraicSpace.AdicThickening.toAmbient :
    ∀ {A : Type u} [CommRing A] (I : Ideal A) (n : ℕ+),
      spec I n ⟶ ofOver (Over.mk (𝟙 (Spec (CommRingCat.of A)))))

#check (AlgebraicGeometry.AlgebraicSpace.AdicThickening.specTransition :
    ∀ {A : Type u} [CommRing A] (I : Ideal A) (n : ℕ+),
      spec I n ⟶ spec I (n + 1))

end AlgebraicGeometry.AlgebraicSpace.AdicThickening
