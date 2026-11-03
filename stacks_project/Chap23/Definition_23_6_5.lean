/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DividedPowers.DifferentialGraded.OfPredifferential
import StacksCheckRecall

@[expose] public section

universe u v

variable (R : Type u) [CommRing R]

/- Definition 23.6.5 (09PJ): a nonnegative strictly graded-commutative chain DGA equipped with
divided powers on its positive even part, compatible with the chain differential. -/

