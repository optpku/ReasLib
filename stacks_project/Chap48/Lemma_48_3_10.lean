/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pushforward.GlobalTrace
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalClosed

noncomputable section

universe u

/- Lemma 48.3.10: for a morphism `f : X ⟶ Y` of quasi-compact, quasi-separated schemes,
the sheafy trace induces an isomorphism from the global derived Hom of `L` into `a.obj K` to
the global derived Hom of derived pushforward of `L` into `K`. -/

