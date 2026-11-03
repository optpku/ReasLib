/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.Tactic.CrossRefAttribute

/-!
# Iterated localizations at two submonoids

@stack 02C6

This file names the canonical equivalence between localization at a supremum and localization
in two stages. The underlying localization predicate and uniqueness equivalence are provided by
Mathlib.
-/

@[expose] public section

noncomputable section

universe u

namespace Localization

variable {A : Type u} [CommRing A]

end Localization
