/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.Composition.BaseChange
import Mathlib.Tactic.CrossRefAttribute
import StacksCheckRecall

/-!
# Base change of composition of families of cycles on fibres
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 62.13.3
The formation of `α ∘ β` is compatible with arbitrary base change, for
nonnegative degrees, under the canonical identification of the resulting
fibres.
-/

