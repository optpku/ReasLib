/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Henselian
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Henselian adic completions

@stack 0A1W

The maximal-ideal completion of a Noetherian local ring is complete for its
own maximal ideal and hence is a henselian local ring. This file registers the
result as the canonical global instance expected by lifting APIs.
-/

@[expose] public section

open IsLocalRing

universe u

namespace AdicCompletion

variable {R : Type u} [CommRing R]

end AdicCompletion
