/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Ideal.AssociatedPrime.ProductInjective
import StacksCheckRecall

/-!
# Lemma 15.23.12

@stack 0AV7

The associated-prime localization criterion is owned by the shared associated-prime leaf.
-/

@[expose] public section

/- Lemma 15.23.12: a module map is injective if it is injective after localization at every prime
or the prime is not associated to the source. -/

/- The stronger bundled-index form is also available for consumers that already have associated
prime hypotheses. -/

