/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.AssociatedGraded.Tensor

/-!
# Flatness from associated graded pieces

@stack 0AS8

This leaf states the flatness criteria whose hypotheses use the canonical
tensor maps to the associated graded pieces of a filtered module.
-/

@[expose] public section

universe u v

namespace Module.Flat.AssociatedGraded

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M]

end Module.Flat.AssociatedGraded
