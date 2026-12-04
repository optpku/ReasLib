/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Krull dimension and Henselian rings

This module re-exports Mathlib's theory of Krull dimension, defined using chains of
prime ideals, together with its theory of Henselian rings and Henselian local rings.
It also makes mathematical cross-reference attributes available.
-/

@[expose] public section

universe u

namespace HenselianLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]

end HenselianLocalRing
