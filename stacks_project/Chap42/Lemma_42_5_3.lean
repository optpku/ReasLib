/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.LocalRing.TameSymbol.TotalFractionRing.FiniteExtension
import StacksCheckRecall

@[expose] public section

noncomputable section

open IsLocalRing
open scoped BigOperators nonZeroDivisors

universe u v

/- Lemma 42.5.3: for a finite injective extension of a one-dimensional Noetherian local
ring whose quotient is annihilated by a maximal-ideal power and whose maximal ideal is not
associated to the extension, the tame symbol of two nonzerodivisors is the product of the
residue-field norms of the symbols in all maximal localizations. -/

