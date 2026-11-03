/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.BivariantClass.OverField.Commutation
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

/- Lemma 42.61.3: after base change to `X ⨯ Z`, every bivariant class on
`X ⟶ Spec k` commutes with every bivariant class on `Y ⟶ Z`; the canonical
common pullback is identified with `X ⨯ Y`. -/

