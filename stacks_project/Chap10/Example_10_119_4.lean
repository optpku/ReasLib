/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import ReasLib.RingTheory.CohenMacaulay.Module
public import ReasLib.RingTheory.LocalRing.Kollar

/-!
# A Power-Series Example of Kollár's Exceptional Extension

This file models `k[[x, y]]/(y ^ 2)` and the finite extension
`k[[x, y]]/(y ^ 2) → k[[x, z]]/(z ^ 2)` induced by `x ↦ x` and `y ↦ x * z`.
The iterated map sends `y` to `x ^ n * z`.

@stack 00PA
-/

@[expose] public section

noncomputable section

universe u

namespace IsLocalRing.Kollar.DualNumberPowerSeries

variable (k : Type u) [Field k]

/-- The ambient power-series ring `k[[x, y]]`. -/
abbrev SourceAmbient : Type u :=
  MvPowerSeries (Fin 2) k

/-- The ambient power-series ring `k[[x, z]]`. -/
abbrev TargetAmbient : Type u :=
  MvPowerSeries Bool k

/-- The source coordinate `x`. -/
def sourceX : SourceAmbient k :=
  MvPowerSeries.X (0 : Fin 2)

/-- The source coordinate `y`. -/
def sourceY : SourceAmbient k :=
  MvPowerSeries.X (1 : Fin 2)

/-- The target coordinate `x`. -/
def targetX : TargetAmbient k :=
  MvPowerSeries.X false

/-- The target coordinate `z`. -/
def targetZ : TargetAmbient k :=
  MvPowerSeries.X true

/-- The source square-zero ideal `(y ^ 2)`. -/
def sourceIdeal : Ideal (SourceAmbient k) :=
  Ideal.span ({sourceY k ^ 2} : Set (SourceAmbient k))

/-- The target square-zero ideal `(z ^ 2)`. -/
def targetIdeal : Ideal (TargetAmbient k) :=
  Ideal.span ({targetZ k ^ 2} : Set (TargetAmbient k))

/-- The source ring `k[[x, y]]/(y ^ 2)`. -/
abbrev SourceRing : Type u :=
  SourceAmbient k ⧸ sourceIdeal k

/-- The target ring `k[[x, z]]/(z ^ 2)`. -/
abbrev TargetRing : Type u :=
  TargetAmbient k ⧸ targetIdeal k

/-- The substitution sending the source coordinates to `x` and `x ^ n * z`. -/
def substitution (n : ℕ) : Fin 2 → TargetAmbient k :=
  ![targetX k, targetX k ^ n * targetZ k]

/-- The class of the source coordinate `x`. -/
def sourceXClass : SourceRing k :=
  Ideal.Quotient.mk (sourceIdeal k) (sourceX k)

/-- The class of the source coordinate `y`. -/
def sourceYClass : SourceRing k :=
  Ideal.Quotient.mk (sourceIdeal k) (sourceY k)

/-- The class of the target coordinate `x`. -/
def targetXClass : TargetRing k :=
  Ideal.Quotient.mk (targetIdeal k) (targetX k)

/-- The class of the target coordinate `z`. -/
def targetZClass : TargetRing k :=
  Ideal.Quotient.mk (targetIdeal k) (targetZ k)

end IsLocalRing.Kollar.DualNumberPowerSeries

