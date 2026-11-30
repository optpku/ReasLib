/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Reduced ideals

Small ideal-side consequences of reducedness that are independent of spectrum constructions.
-/

@[expose] public section