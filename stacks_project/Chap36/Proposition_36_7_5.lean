/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison.AffineDiagonal
public import stacks_project.Chap36.Lemma_36_4_1

@[expose] public section

open CategoryTheory Limits

universe u

/- Proposition 36.7.5: for a quasi-compact scheme with affine diagonal, the canonical
comparison functor is an equivalence with the derived coherator composite as quasi-inverse. -/

