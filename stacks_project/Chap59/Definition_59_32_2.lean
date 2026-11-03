/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.RingTheory.Henselian
import ReasLib.RingTheory.Henselian.SimpleRoot
import StacksCheckRecall

@[expose] public section

universe u

variable (R : Type u) [CommRing R] [IsLocalRing R]

/- Definition 59.32.2: a commutative local ring is henselian when every monic
polynomial with a simple residue-field root lifts to a root in the ring. -/

