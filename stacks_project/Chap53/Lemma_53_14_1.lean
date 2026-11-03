/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Pushout.CompletedLocalRing

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 53.14.1: in the pushout of a separated finite-type scheme `X'` of dimension
at most one with `Spec k'` along `Spec (∀ j, k'₁ j)`, the completed local ring of
`X` at the image point, `k'`, the product of the completed local rings of `X'` at the
branch points, and the product of the branch fields form a pullback square. The horizontal
maps are the canonical maps from completed local rings to the indicated residue fields. -/

