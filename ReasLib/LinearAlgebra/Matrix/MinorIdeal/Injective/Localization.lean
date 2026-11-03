/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Localized coordinate maps

This leaf records the prime-localization bridge used by the rank-minor
injectivity criterion.

@stack 00MX
-/

universe u

namespace LinearMap.Localization

variable {R : Type u} [CommRing R]
variable {m n : ℕ}

end LinearMap.Localization
