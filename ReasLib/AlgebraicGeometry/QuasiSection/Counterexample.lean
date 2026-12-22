/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AffineSpace.PolynomialLine
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# A candidate for failure of finite quasi-sections

For a polynomial `f` in `ℂ[t][x]`, this module defines the map from the
principal open `D(f)` of the affine plane to the affine `t`-line. It defines
the property that a closed subscheme of `D(f)` maps finitely and surjectively
to the line, and supplies `(xt - 2)(x - t + 3)` as a candidate for studying
failure of this property.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial

namespace AlgebraicGeometry.NoQuasiSection

/-- The image of `t - α` in `ℂ[t][x]` under the coefficient embedding. -/
def linearFactor (α : ℂ) : Polynomial (Polynomial ℂ) :=
  C (X - C α : Polynomial ℂ)

/-- The affine scheme `Spec(ℂ[x, t, 1/f])`. -/
def ambient (f : Polynomial (Polynomial ℂ)) : Scheme :=
  Spec (CommRingCat.of (Localization.Away f))

/-- The morphism from `ambient f` to `Scheme.polynomialLine ℂ` induced by coefficient inclusion
and localization away from `f`. -/
def toBase (f : Polynomial (Polynomial ℂ)) : ambient f ⟶ Scheme.polynomialLine ℂ :=
  Spec.map (CommRingCat.ofHom ((algebraMap (Polynomial (Polynomial ℂ)) (Localization.Away f)).comp C))

/-- The existence of a closed subscheme of `ambient f` whose composite with
`toBase f` is finite and surjective. -/
def HasFiniteSurjectiveClosedSubscheme (f : Polynomial (Polynomial ℂ)) : Prop :=
  ∃ (Z : Scheme) (i : Z ⟶ ambient f),
    IsClosedImmersion i ∧ IsFinite (i ≫ toBase f) ∧ Surjective (i ≫ toBase f)

/-- The explicit polynomial `(x * t - 2) * (x - t + 3)` in `ℂ[t][x]`. -/
def candidate : Polynomial (Polynomial ℂ) :=
  (X * C (X : Polynomial ℂ) - C (C (2 : ℂ))) *
    (X - C (X : Polynomial ℂ) + C (C (3 : ℂ)))

end AlgebraicGeometry.NoQuasiSection
