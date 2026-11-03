/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Envelope.BaseChange
import StacksCheckRecall

@[expose] public section

open CategoryTheory

universe u

/- Lemma 42.22.3: if `X` and `X'` are locally of finite type over a universally
catenary scheme `S` with dimension function `δ`, then the base change of an envelope
`f : Y ⟶ X.left` along an `S`-morphism `g : X' ⟶ X` is again an envelope. -/

