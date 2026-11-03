/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.DescentDatum.Reconstruction
import StacksCheckRecall

@[expose] public section

universe u

/- Lemma 35.3.7: a module descent datum along a faithfully flat ring map is
effective if and only if its canonical reconstruction map
`A ⊗[R] H⁰(D) ⟶ N` is an isomorphism. -/

