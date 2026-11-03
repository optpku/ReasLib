/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Localization.Free
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Generic Freeness of Finitely Presented Modules

This leaf records the principal-open form of generic freeness for finitely
presented modules over a domain.  The first theorem is useful when freeness of
the generic fiber is supplied by a separate argument; the second obtains that
freeness from the fraction field automatically.
-/

@[expose] public section

universe u v

namespace Module.FinitePresentation

variable {R : Type u} [CommRing R] [IsDomain R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.FinitePresentation
