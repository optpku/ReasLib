/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Finiteness.FiniteTypeLocal
public import Mathlib.RingTheory.Localization.Away.Basic
public import ReasLib.AlgebraicGeometry.PrimeSpectrum.Notation

/-!
# Localization maps for basic opens

Given a ring homomorphism `φ : A →+* B` and elements `a : A` and `b : B`,
`Localization.awayMulMap` maps the localization of `A` at `a` into the
localization of `B` at `φ a * b`. It first applies the map induced by `φ`
after inverting `a` and `φ a`, then further localizes at `b`. On prime
spectra this restricts the map induced by `φ` to the intersection of the
basic opens defined by `φ a` and `b`, with image in the basic open defined
by `a`.
-/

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

