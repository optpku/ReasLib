/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Coherent.Noetherian
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 30.10.1: for a Noetherian scheme `X` and a coherent module `ℱ` on `X`, every
monotone ℕ-indexed chain of quasicoherent subobjects of `ℱ` is eventually constant. -/

