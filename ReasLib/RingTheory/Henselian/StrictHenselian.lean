/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Henselian
public import Mathlib.FieldTheory.IsSepClosed

@[expose] public section

/-!
# Strict Henselian Local Rings

A local ring is strictly henselian if it is henselian and its residue field is separably
algebraically closed.

## Main definitions

* `StrictHenselianLocalRing` — henselian local ring with separably closed residue field.

## Main results

* Separably closed fields are strictly henselian.
-/

open IsLocalRing

universe u

section

variable (R : Type u) [CommRing R]

/-- A local ring is strictly henselian if it is henselian and its residue field is separably
algebraically closed. -/
@[stacks 04GK]
class StrictHenselianLocalRing : Prop extends HenselianLocalRing R, IsSepClosed (ResidueField R)

variable (K : Type u) [Field K] [IsSepClosed K]

end
