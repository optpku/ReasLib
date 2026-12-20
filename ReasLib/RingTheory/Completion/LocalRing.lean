/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Complete Local Rings

A complete local ring is a local ring that is complete for the adic topology defined by its
maximal ideal.

## Main definitions

* `IsCompleteLocalRing` — class combining `IsLocalRing` and `IsAdicComplete` for the maximal ideal.
-/

universe u

open IsLocalRing

section

variable (R : Type u) [CommRing R]

/-- A complete local ring is a local ring that is complete for the adic topology defined by its
maximal ideal. -/
@[stacks 0324]
class IsCompleteLocalRing : Prop extends IsLocalRing R, IsAdicComplete (maximalIdeal R) R

variable {R}

/-- Any local ring that is adically complete with respect to its maximal ideal is a complete local
ring. -/
instance [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R] : IsCompleteLocalRing R := {}

end
