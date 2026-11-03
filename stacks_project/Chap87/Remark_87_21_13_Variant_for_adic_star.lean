/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.AdicStarLocalMorphismProperty.Composition
import StacksCheckRecall

/-!
# Composition of local morphism properties of locally adic-star spaces

A composition-stable local property of continuous homomorphisms of adic-star
rings is preserved by composition of morphisms of locally adic-star formal
algebraic spaces, in each affine étale and covering formulation.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

universe u v

/- Remark 87.21.13 (Variant for adic-star): a composition-stable local property
of continuous homomorphisms of adic-star rings induces a composition-stable
property of morphisms of locally adic-star formal algebraic spaces. -/

#check (TopologicalRing.IsAdicStarRing.IsStableUnderComposition :
  (∀ {A B : Type u}
      [CommRing A] [TopologicalSpace A] [IsAdicStarRing A]
      [CommRing B] [TopologicalSpace B] [IsAdicStarRing B],
      (B →+* A) → Prop) → Prop)

