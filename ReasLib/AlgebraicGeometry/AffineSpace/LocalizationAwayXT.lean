/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AffineSpace.PolynomialLine
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# A localized affine-space morphism

This file constructs the morphism from the spectrum of
`ℂ[x, t, 1 / (x * t)]` to the spectrum of `ℂ[t]`, together with an explicit
section over the basic open where `t` is invertible.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial

namespace AlgebraicGeometry.LocalizationAwayXT

/-- The fiber coordinate `x` in `(ℂ[t])[x]`. -/
def x : Polynomial (Polynomial ℂ) :=
  Polynomial.X

/-- The element `x * t` of `(ℂ[t])[x]` that is inverted. -/
def xt : Polynomial (Polynomial ℂ) :=
  Polynomial.C Polynomial.X * x

/-- The localized coordinate ring `ℂ[x, t, 1 / (x * t)]`. -/
abbrev CoordRing : Type :=
  Localization.Away xt

/-- Evaluation of `(ℂ[t])[x]` at `x = 1`, with values in `ℂ[t]`. -/
def evalAtOne : Polynomial (Polynomial ℂ) →+* (Polynomial ℂ) :=
  Polynomial.evalRingHom 1

/-- The localization map induced by evaluation at `x = 1`. -/
def localSectionRingHom : CoordRing →+* Localization.Away (evalAtOne xt) :=
  Localization.awayMap evalAtOne xt

/-- The affine total space `Spec(ℂ[x, t, 1 / (x * t)])`. -/
abbrev scheme : Scheme :=
  Spec (CommRingCat.of CoordRing)

/-- The ring homomorphism from the base coordinate ring to the localized ring. -/
def toBaseRingHom : Polynomial ℂ →+* CoordRing :=
  (algebraMap (Polynomial (Polynomial ℂ)) CoordRing).comp (algebraMap (Polynomial ℂ) (Polynomial (Polynomial ℂ)))

/-- The affine morphism from the total space to the base scheme. -/
def toBase : scheme ⟶ Scheme.polynomialLine ℂ :=
  Spec.map (CommRingCat.ofHom toBaseRingHom)

/-- The open immersion of `Spec(ℂ[t][1 / t])` into the base scheme. -/
abbrev awayUnit : Spec (CommRingCat.of (Localization.Away (evalAtOne xt))) ⟶ Scheme.polynomialLine ℂ :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℂ) (Localization.Away (evalAtOne xt))))

/-- The basic open of the base scheme on which `t` is invertible. -/
abbrev unitOpen : (Scheme.polynomialLine ℂ).Opens :=
  awayUnit.opensRange

/-- The explicit morphism from the open `unitOpen` to the total space. -/
def localSection : unitOpen.toScheme ⟶ scheme :=
  awayUnit.isoOpensRange.inv ≫ Spec.map (CommRingCat.ofHom localSectionRingHom)

end AlgebraicGeometry.LocalizationAwayXT
