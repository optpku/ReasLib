/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Polynomial.Equalizer

/-!
# An open immersion which is not a localization

@stack 00F1

This file names the two rings, the presentation map, its relation, the three
generators of the punctured ring, and the induced map on spectra from the
source example.  Polynomial division, chart gluing, and unit calculations are
proof-stage material and are not exposed as parallel Chapter-level APIs.
-/

@[expose] public section

noncomputable section

open Polynomial PrimeSpectrum Topology
open scoped Polynomial.Bivariate

namespace Algebra.Example_10_27_4

/-- The ring `R = {f ∈ ℚ[z] | f(0) = f(1)}`. -/
abbrev BaseRing : Type := Polynomial.equalEndpoint ℚ

/-- The relation `A^3-B^2+AB` in `ℚ[A,B]`, modeled by `ℚ[X][Y]`. -/
def relation : ℚ[X][Y] := Polynomial.C (X ^ 3) - Y ^ 2 + Polynomial.C X * Y

/-- The principal relation ideal of the presentation. -/
def presentationIdeal : Ideal ℚ[X][Y] :=
  Ideal.span ({relation} : Set ℚ[X][Y])

/-- The quotient by the displayed relation. -/
abbrev PresentationRing : Type := ℚ[X][Y] ⧸ presentationIdeal

/-- Evaluation at `r` on the equal-endpoint ring. -/
def evaluation (r : ℚ) : BaseRing →+* ℚ :=
  (Polynomial.evalRingHom r).comp (Polynomial.equalEndpoint ℚ).val.toRingHom

/-- The point `m_r` of `Spec(R)` given by evaluation at `r`. -/
def evaluationPoint (r : ℚ) : PrimeSpectrum BaseRing :=
  PrimeSpectrum.comap (evaluation r) (IsLocalRing.closedPoint ℚ)

namespace Away

/-- The ambient element `(a^2-a)/(z-a)+z`. -/
def linearFractionalAmbient (a : ℚ) : Localization.Away (X - Polynomial.C a) :=
  algebraMap (Polynomial ℚ) (Localization.Away (X - Polynomial.C a)) X +
    algebraMap ℚ (Localization.Away (X - Polynomial.C a)) (a ^ 2 - a) *
      IsLocalization.Away.invSelf (X - Polynomial.C a)

end Away

#check @Ideal.Quotient.liftₐ
#check @PrimeSpectrum.comap

end Algebra.Example_10_27_4
