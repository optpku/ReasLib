/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RelativeCycle.BaseChange
import StacksCheckRecall

/-!
# Lemma 62.6.16

Base change of relative cycles along a universal homeomorphism inducing
residue-field isomorphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/- Lemma 62.6.16: if `g : S' ⟶ S` is a universal homeomorphism of locally
Noetherian schemes inducing residue-field isomorphisms, and if `f : X ⟶ S` is
locally of finite type, then base change along `g` is a bijection
`z(X/S, r) → z(X'/S', r)` where `X' = S' ×_S X`. -/

