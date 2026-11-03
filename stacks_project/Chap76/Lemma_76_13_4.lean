/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Over.FormallyLifting.BaseChange
import StacksCheckRecall

/-!
# Base change of formally smooth, étale, and unramified transformations

In a fibre product of transformations of functors on `(Sch/S)_fppf`, formal
smoothness, formal étaleness, and formal unramifiedness of `a : F ⟶ G` pass to
the base change `a' = pullback.fst b a`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open AlgebraicGeometry.Scheme.Over

universe u v

/- Lemma 76.13.4 (1): If `a` is formally smooth, then the base change
`a' = pullback.fst b a` is formally smooth.
-/

/- Lemma 76.13.4 (2): If `a` is formally étale, then the base change
`a' = pullback.fst b a` is formally étale.
-/

/- Lemma 76.13.4 (3): If `a` is formally unramified, then the base change
`a' = pullback.fst b a` is formally unramified.
-/

