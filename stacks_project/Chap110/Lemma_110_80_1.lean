/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Module.Descent.NonFPQC

@[expose] public section

universe u

/- Lemma 110.80.1: there exists a ring `A` and an infinite family of flat ring maps
`algebraMap A (A_ i)` such that every `A`-module `M` is the equalizer of
`∏ i, M ⊗[A] A_ i ⇉ ∏ i j, M ⊗[A] (A_ i ⊗[A] A_ j)`, but no finite subfamily has the
same property for every module. -/

