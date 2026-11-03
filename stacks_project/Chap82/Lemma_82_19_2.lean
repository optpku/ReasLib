/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.FirstChernFlatPullback
import StacksCheckRecall

/-!
# Flat pullback of first-Chern intersection on algebraic spaces

In Situation 82.2.1, flat pullback of relative dimension `r` commutes with
intersecting a cycle by the first Chern class of an invertible sheaf.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

open AlgebraicGeometry.AlgebraicSpace.Hom

/- Lemma 82.19.2: In Situation 82.2.1 let `X`, `Y / B` be good. Let
`f : X ⟶ Y` be a flat morphism of relative dimension `r`. Let `L` be an
invertible sheaf on `Y`. Let `α` be a `(k + 1)`-cycle on `Y`. Then
`f^*(c1(L) ∩ α) = c1((Modules.pullback f).obj L) ∩ f^* α` in
`chowGroup pX δ (k + (r : ℤ))`. This is the source equality in
`CH_{k+r-1}(X)` for a `k`-cycle, after the Chern-cap indexing
`k_src = k + 1`. The left-hand side uses canonical flat pullback on Chow
groups; the right-hand side caps the pulled-back invertible sheaf against
the cycle-level flat pullback of `α`. -/

