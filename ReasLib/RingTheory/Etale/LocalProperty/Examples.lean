/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import ReasLib.RingTheory.CohenMacaulay.Module
public import ReasLib.RingTheory.Depth
public import ReasLib.RingTheory.Gorenstein.Local
public import ReasLib.RingTheory.Normal.Ring
public import ReasLib.RingTheory.Etale.LocalProperty
import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.QuasiFinite.Basic
public import ReasLib.RingTheory.KrullDimension.Fiber
public import Mathlib.RingTheory.RegularLocalRing.Defs
import ReasLib.RingTheory.Etale.Neighborhood.LocalConsequences
import ReasLib.RingTheory.RegularLocalRing.Fiber

/-!
# Local-ring properties invariant at étale primes

Discrete valuation, reducedness, normality, Noetherian depth, Noetherian Cohen–Macaulayness,
and Gorensteinness are invariant at corresponding primes of étale algebras.
-/

@[expose] public section

universe u

namespace LocalRingProperty

/-- A local ring which is a discrete valuation ring. -/
def isDiscreteValuationLocalRing (R : Type u) [CommRing R] [IsLocalRing R] : Prop :=
  IsDomain R ∧ ∀ [IsDomain R], IsDiscreteValuationRing R

/-- A local ring is a discrete valuation ring precisely when it is a domain satisfying
`IsDiscreteValuationRing`. -/
theorem isDiscreteValuationLocalRing_iff (R : Type u) [CommRing R] [IsLocalRing R] :
    isDiscreteValuationLocalRing R ↔
      IsDomain R ∧ ∀ [IsDomain R], IsDiscreteValuationRing R :=
  Iff.rfl

/-- A local ring that is Noetherian of depth `k`. -/
def isNoetherianOfDepth (k : ℕ) (R : Type u) [CommRing R] [IsLocalRing R] : Prop :=
  IsNoetherianRing R ∧ moduleDepth R R = k

/-- A local ring is Noetherian of depth `k` if and only if it is Noetherian and
`moduleDepth R R = k`. -/
theorem isNoetherianOfDepth_iff (k : ℕ) (R : Type u) [CommRing R] [IsLocalRing R] :
    isNoetherianOfDepth k R ↔ IsNoetherianRing R ∧ moduleDepth R R = k :=
  Iff.rfl

/-- A local ring that is Noetherian and Cohen–Macaulay as a module over itself. -/
def isNoetherianCohenMacaulay (R : Type u) [CommRing R] [IsLocalRing R] : Prop :=
  IsNoetherianRing R ∧ ∀ [IsNoetherianRing R], Module.CohenMacaulay R R

/-- A local ring is Noetherian and Cohen–Macaulay if and only if it is Noetherian and
Cohen–Macaulay as a module over itself. -/
theorem isNoetherianCohenMacaulay_iff (R : Type u) [CommRing R] [IsLocalRing R] :
    isNoetherianCohenMacaulay R ↔
      IsNoetherianRing R ∧ ∀ [IsNoetherianRing R], Module.CohenMacaulay R R :=
  Iff.rfl

end LocalRingProperty
