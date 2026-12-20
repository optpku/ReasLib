/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Hypersurfaces defined by sums of p-th powers

This file provides the coordinate rings and explicit nilpotent witnesses for
hypersurfaces with equation `1 + s X^p + t Y^p`.
-/

@[expose] public section

noncomputable section

universe u v

namespace MvPolynomial.PthPowerHypersurface

/-- The polynomial `1 + s X₀^p + t X₁^p` over a commutative ring. -/
def relation {K : Type u} [CommRing K] (p : ℕ) (s t : K) :
    MvPolynomial (Fin 2) K :=
  1 + C s * X (0 : Fin 2) ^ p + C t * X (1 : Fin 2) ^ p

/-- The coordinate ring of the hypersurface with equation
`1 + s X₀^p + t X₁^p = 0`. -/
abbrev Ring {K : Type u} [CommRing K] (p : ℕ) (s t : K) :=
  MvPolynomial (Fin 2) K ⧸
    Ideal.span ({relation p s t} : Set (MvPolynomial (Fin 2) K))

/-- The class of `1 + a X₀ + b X₁` in the p-th-power hypersurface ring. -/
def witness {K : Type u} [CommRing K] (p : ℕ) (s t a b : K) : Ring p s t :=
  Ideal.Quotient.mk _ (1 + C a * X (0 : Fin 2) + C b * X (1 : Fin 2))

namespace RationalFunctionPlane

/-- The rational function field in two variables over the prime field of
characteristic `p`. -/
abbrev BaseField (p : ℕ) [Fact p.Prime] : Type :=
  FractionRing (MvPolynomial (Fin 2) (ZMod p))

/-- The first coordinate rational function in `BaseField p`. -/
def s (p : ℕ) [Fact p.Prime] : BaseField p :=
  algebraMap (MvPolynomial (Fin 2) (ZMod p)) (BaseField p) (X (0 : Fin 2))

/-- The second coordinate rational function in `BaseField p`. -/
def t (p : ℕ) [Fact p.Prime] : BaseField p :=
  algebraMap (MvPolynomial (Fin 2) (ZMod p)) (BaseField p) (X (1 : Fin 2))

/-- The coordinate ring of the rational-function-plane p-th-power
hypersurface. -/
abbrev baseRing (p : ℕ) [Fact p.Prime] : Type :=
  Ring p (s p) (t p)

/-- The coordinate ring after extending the two coefficients to a field `L`. -/
abbrev baseChangeRing (p : ℕ) [Fact p.Prime] (L : Type v) [Field L]
    [Algebra (BaseField p) L] : Type v :=
  Ring p (algebraMap (BaseField p) L (s p))
    (algebraMap (BaseField p) L (t p))

end RationalFunctionPlane

end MvPolynomial.PthPowerHypersurface
