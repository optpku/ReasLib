/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Bounded.NegativeObjects
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w v u

/-Lemma 57.10.5: Let `𝒜` be an abelian category with enough negative objects.
For a morphism `f : X ⟶ X'` in `Dᵇ(𝒜)`, with `Hⁱ(X) = 0` for `b < i` and
`Hⁱ(X') = 0` for `b ≤ i`, there exist `N` and
`g : (DerivedCategory.Bounded.singleFunctor C b).obj N ⟶ X` such that
`topCohomologyMap b X g` is epi, every map
`(DerivedCategory.Bounded.homologyFunctor C b).obj X ⟶ N` is zero, and
`g ≫ f = 0`. -/

