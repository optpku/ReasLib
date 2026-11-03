/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Catenary.Universally

@[expose] public section

/-!
# Catenarity Under Quotients

@stack 00NK

The quotient instances are global because they are canonical closure facts for
the two catenarity owners.
-/

universe u v

section

variable {R : Type u} [CommRing R] (I : Ideal R)

end
