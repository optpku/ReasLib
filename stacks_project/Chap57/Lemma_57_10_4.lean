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

/- Lemma 57.10.4: Let `𝒜` be an abelian category with enough negative objects.
For `X ∈ Dᵇ(𝒜)` whose cohomology vanishes above `b`, there are an object `N`
and a map `N[-b] ⟶ X` whose induced map `N ⟶ Hᵇ(X)` is an epimorphism and
for which every map `Hᵇ(X) ⟶ N` is zero. -/

