/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Regular.SMul
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Imports for regular local rings in dimension one

This module re-exports Mathlib's theory of regular local rings and regular scalar
actions. A Noetherian local ring is regular when the minimal number of
generators of its maximal ideal equals its Krull dimension. A scalar is regular
on a module when multiplication by that scalar is injective.
-/

@[expose] public section

universe u

open IsLocalRing

namespace IsRegularLocalRing

end IsRegularLocalRing
