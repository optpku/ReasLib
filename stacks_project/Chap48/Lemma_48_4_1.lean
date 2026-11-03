/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.BaseChange.RightAdjoint
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 48.4.1: for a cartesian square of quasi-compact quasi-separated schemes,
Tor independence of `f` and `g` makes the canonical right-adjoint base-change mate
`a' ⋙ Rg'_* ⟶ Rg_* ⋙ a` an isomorphism. -/

/- Flatness of `g` is the source's stated sufficient condition for Tor independence. -/

