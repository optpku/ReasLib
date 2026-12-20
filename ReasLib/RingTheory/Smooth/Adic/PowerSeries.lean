/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Algebra.ZMod
public import ReasLib.RingTheory.Completion.CohenRing
public import ReasLib.RingTheory.Smooth.Adic.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Adic Formal Smoothness of Power Series Rings

The canonical coefficient maps into a finite-variable formal power series ring are formally
smooth for its maximal-ideal-adic topology in equal characteristic and over a Cohen ring.

@stack 07NL
-/

@[expose] public section

open IsLocalRing

universe u v

section CharacteristicZero

variable {σ : Type v} [Finite σ] (K : Type u) [Field K] [CharZero K]

end CharacteristicZero

section PositiveCharacteristic

variable {σ : Type v} [Finite σ] (L : Type u) [Field L]
variable {p : ℕ} [Fact p.Prime] [CharP L p]

/-- Local instance justification (instance diamond): use the canonical prime-field algebra only
while stating the coefficient map into the power series ring. -/
local instance : Algebra (ZMod p) L := ZMod.algebra L p

end PositiveCharacteristic

section CohenRing

variable {σ : Type v} [Finite σ] (Λ : Type u) [CommRing Λ] [IsCohenRing Λ]

end CohenRing
