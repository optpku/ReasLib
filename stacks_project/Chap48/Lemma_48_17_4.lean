/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.ClosedImmersion

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

/- Lemma 48.17.4: for a closed immersion `i : X ⟶ Y` in
`Scheme.FiniteTypeSeparatedOver S`, upper shriek along `i` is naturally isomorphic to
derived internal Hom from `𝒪_X`. -/

