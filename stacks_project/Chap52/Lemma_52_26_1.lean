/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Picard.Torsion
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory
open scoped ENat

universe u

/- Lemma 52.26.1: Let A be a Noetherian local ring and f a nonzerodivisor in its
maximal ideal. Assume depth(A/fA) ≥ 2, equivalently depth(A) ≥ 3. Pullback from
the Picard group of the punctured spectrum of A to that of A/fA is injective
on torsion. -/

