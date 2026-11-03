/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.QuasiCompact.Descent
import StacksCheckRecall

/-!
# Descent of quasi-compact morphisms of algebraic spaces

Quasi-compactness of morphisms of algebraic spaces descends along universally
open surjections.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

/- Lemma 67.8.7: Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme
`S`, and let `g : Y' ⟶ Y` be universally open and surjective. If a base change of
`f` along `g` is quasi-compact, then `f` is quasi-compact. -/

