/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Over.FormallyLifting.EtaleSurjective
import StacksCheckRecall

/-!
# Étale-on-top permanence for formally smooth, étale, and unramified transformations

If `a : F ⟶ G` is a representable, surjective, and étale transformation of
functors on `(Sch/S)_fppf`, then formal smoothness, étaleness, or unramifiedness
of `b : G ⟶ H` passes to `a ≫ b`. Conversely, formal smoothness of `a ≫ b`
yields an étale affine local lift against an affine first-order thickening, while
formal unramifiedness or étaleness of `a ≫ b` implies the same property of `b`.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Over

universe u

/- Lemma 76.13.6 (1): If `a : F ⟶ G` is a representable, surjective, and étale
transformation of functors on `(Sch/S)_fppf` and `b : G ⟶ H` is formally
smooth, then `a ≫ b` (source `b ∘ a`) is formally smooth. -/

/- Lemma 76.13.6 (2): If `a : F ⟶ G` is a representable, surjective, and étale
transformation of functors on `(Sch/S)_fppf` and `b : G ⟶ H` is formally
étale, then `a ≫ b` (source `b ∘ a`) is formally étale. -/

/- Lemma 76.13.6 (3): If `a : F ⟶ G` is a representable, surjective, and étale
transformation of functors on `(Sch/S)_fppf` and `b : G ⟶ H` is formally
unramified, then `a ≫ b` (source `b ∘ a`) is formally unramified. -/

/- Lemma 76.13.6 (4): If `a ≫ b` is formally smooth, then a solid square against
an affine first-order thickening lifts étale-locally on `T'` through an affine
étale morphism `U' ⟶ T'` covering the image of any given point of `T`. -/

/- Lemma 76.13.6 (5): If `a ≫ b` is formally unramified and `a` is representable,
surjective, and étale, then `b` is formally unramified. -/

/- Lemma 76.13.6 (6): If `a ≫ b` is formally étale and `a` is representable,
surjective, and étale, then `b` is formally étale. -/

