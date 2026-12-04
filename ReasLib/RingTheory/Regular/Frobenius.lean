/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RingHom.Flat
public import ReasLib.Algebra.CharP.Frobenius

/-!
# Regular local rings and Frobenius

This module collects the definitions of regular local rings and flat ring homomorphisms
together with characteristic-p results for studying Frobenius, the map sending an
element to its p-th power. These imports include the fact that a ring homomorphism
preserves the vanishing of a natural number in the source ring.
-/

@[expose] public section

universe u

