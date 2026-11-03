/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.NaiveCotangent.FormallySmoothPresentation

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/- Lemma 37.13.13: if `f : X ⟶ Y` factors as an immersion `i : X ⟶ P` followed by
a formally smooth morphism `g : P ⟶ Y`, then `NL(f)` is isomorphic in `D(𝒪_X)` to the
two-term complex `C_{X/P} ⟶ i^* Ω_{P/Y}`, with the conormal sheaf in degree `-1`. -/

