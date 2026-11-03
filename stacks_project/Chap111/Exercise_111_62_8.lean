/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Flat.Depth
import StacksCheckRecall

@[expose] public section

universe u v

/- Exercise 111.62.8: a flat local homomorphism `f : A →+* B` of local Noetherian
rings does not decrease ring depth. Equivalently, if `moduleDepth A A = k` then
`k ≤ moduleDepth B B`. -/

