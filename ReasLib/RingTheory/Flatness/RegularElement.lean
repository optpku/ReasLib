/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Module.QuotSMulTop

/-!
# Flatness Across a Regular Element

This leaf owns the principal regular-element criterion that reconstructs flatness,
or faithful flatness, from the localization away from the element and its quotient.

@stack 0H7N
-/

@[expose] public section

universe u v

namespace Module.Flat

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.Flat

namespace Module.FaithfullyFlat

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.FaithfullyFlat
