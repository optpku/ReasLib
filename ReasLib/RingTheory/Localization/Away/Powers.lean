/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Principal localizations and power factorizations

The localization away from an element is unchanged when the two elements
divide powers of one another.  This criterion is independent of blowups and
is therefore owned by the principal-localization support library.
-/

@[expose] public section

universe u v

namespace IsLocalization.Away

variable {A : Type u} {S : Type v}
variable [CommSemiring A] [CommSemiring S] [Algebra A S]

end IsLocalization.Away
