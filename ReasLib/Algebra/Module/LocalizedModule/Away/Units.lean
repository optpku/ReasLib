/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.End.Units

/-!
# Units on Principal Localized Modules

This leaf specializes the general module-endomorphism unit lemma to canonical
principal localizations of modules.

@stack 051T
-/

@[expose] public section

universe u v

namespace LocalizedModule.Away

variable {R : Type u} [CommSemiring R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

end LocalizedModule.Away
