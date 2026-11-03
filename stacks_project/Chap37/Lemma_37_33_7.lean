/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.TheoremOfCube
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

/- Lemma 37.33.7: let `f : X ⟶ S` and `g : Y ⟶ S` be flat, proper, finitely
presented morphisms satisfying the structure-sheaf base-change hypotheses of
Lemma 37.33.1, with chosen sections `σ` and `τ`. An invertible module on
`pullback f g` that is trivial along `1 × τ`, along `σ × 1`, and on the fiber
over `s` is trivial over the inverse image of some open neighborhood of `s`. -/

