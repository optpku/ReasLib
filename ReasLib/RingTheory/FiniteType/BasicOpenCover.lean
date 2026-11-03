/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Finiteness.FiniteTypeLocal
public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.AlgebraicGeometry.PrimeSpectrum.Notation

@[expose] public section

universe u v w x

/-- The ring homomorphism from `A_f` to `B_(φ(f) * g)` induced by a ring map
`φ : A →+* B` and the two indicated basic-open elements. -/
noncomputable def Localization.awayMulMap {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    (φ : A →+* B) (a : A) (b : B) :
    Localization.Away a →+* Localization.Away (φ a * b) :=
  (IsLocalization.Away.awayToAwayRight (φ a) b :
      Localization.Away (φ a) →+* Localization.Away (φ a * b)).comp
    (Localization.awayMap φ a)

