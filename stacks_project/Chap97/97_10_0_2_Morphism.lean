/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import stacks_project.Chap65.Definition_65_6_3_Hom
public import stacks_project.Chap65.Lemma_65_6_2_OfOver
public import stacks_project.Chap65.Lemma_65_7_3_Pullback
public import stacks_project.Chap66.Definition_66_4_1_Points

/-!
# Relative morphism pairs of algebraic spaces

A test morphism `a : ofOver T ⟶ B` determines fibre products
`pullback a Z.hom` and `pullback a X.hom`. A pair `(a, b)` packages this
test morphism with a morphism over `ofOver T` between those fibre products.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.RelativeHom

/-- A pair `(a, b)` consisting of a test morphism `a : ofOver T ⟶ B` and a
morphism `b` over `ofOver T` from `pullback a Z.hom` to `pullback a X.hom`. -/
structure HomPair {S : Scheme.{u}} {B : AlgebraicSpace S} (Z X : Over B)
    (T : Over S) : Type (u + 1) where
  /-- The test morphism `a : ofOver T ⟶ B`. -/
  base : ofOver T ⟶ B
  /-- The morphism over `ofOver T` between the fibre products with `Z` and `X`. -/
  hom : Over.mk (pullback.fst base Z.hom) ⟶ Over.mk (pullback.fst base X.hom)

namespace HomPair

variable {S : Scheme.{u}} {B : AlgebraicSpace S} {Z X : Over B}

/-- The comparison `T' ×_{a ∘ f, B} Z ⟶ T ×_{a, B} Z` induced by `f : T' ⟶ T`. -/
def fiberMap {T T' : Over S} (f : T' ⟶ T) (p : HomPair Z X T) :
    Limits.pullback (ofOverMap f ≫ p.base) Z.hom ⟶
      Limits.pullback p.base Z.hom :=
  Limits.pullback.map (ofOverMap f ≫ p.base) Z.hom p.base Z.hom
    (ofOverMap f) (𝟙 Z.left) (𝟙 B)
    (Category.comp_id (ofOverMap f ≫ p.base))
    ((Category.comp_id Z.hom).trans (Category.id_comp Z.hom).symm)

/-- View a pair as a morphism `T ×_{a, B} Z ⟶ X`. -/
def toOverMorph {T : Over S} (p : HomPair Z X T) :
    Limits.pullback p.base Z.hom ⟶ X.left :=
  p.hom.left ≫ Limits.pullback.snd p.base X.hom

end HomPair

end AlgebraicGeometry.AlgebraicSpace.RelativeHom
