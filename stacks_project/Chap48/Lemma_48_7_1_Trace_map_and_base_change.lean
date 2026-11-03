/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.BaseChange.Trace
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/- Lemma 48.7.1 (Trace map and base change): for a Tor-independent cartesian square
of quasi-compact and quasi-separated schemes, the canonical base-change map followed by
its inverse mate and the counit for `f'` equals the pullback of the counit for `f`. -/

