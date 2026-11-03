/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.RelativeForms
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

/- Lemma 50.17.5
With notation as in More on Morphisms, Lemma 37.17.3, for every `a : ℕ` there is a unique
arrow `Rb_* Ω^a_{X'/S} ⟶ Ω^a_{X/S}` in `D(O_X)` whose composition with
`Ω^a_{X/S} ⟶ Rb_* Ω^a_{X'/S}` is the identity on `Ω^a_{X/S}`. -/

