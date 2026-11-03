/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Finite
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry ENat

universe u

/- Lemma 58.20.1: for a finite morphism from a scheme to the spectrum of a
Noetherian local ring, if every closed-point stalk has depth at least two, then
the source is the spectrum of the section ring over the inverse image of the
punctured spectrum. -/

