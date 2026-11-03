/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Morphism.OpenImmersion.Pullback
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory CommRingCat

universe u

/- Lemma 32.5.2: in a cartesian square `B → R ← R'` with pullback ring `B'`, if an open
`W' ⊆ Spec(R')` is a finite union of basic opens `D(f_i)` such that `t(f_i) = s(g_i)` for
`g_i ∈ B` and the canonical map `B[1/g_i] → R[1/s(g_i)]` is bijective, then the induced
morphism `W' ⟶ Spec(B')` is an open immersion. -/

