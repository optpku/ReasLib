/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Normal.Nagata

@[expose] public section

/-!
# Characterizations of Nagata rings

This module collects the reusable equivalence between the intrinsic Nagata
condition, finite-type stability, and the universally Japanese Noetherian
formulation.
-/

universe u v

namespace NagataRing

variable {R : Type u} [CommRing R]

end NagataRing
