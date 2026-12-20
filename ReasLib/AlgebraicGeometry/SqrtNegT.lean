/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The affine family defined by a square root of `-t`

Over the complex affine line with coordinate `t`, the total space is the spectrum
of the algebra obtained by adjoining a root of `u² + t` to `ℂ[t]`. The morphism
to the base is induced by the inclusion of the coefficient algebra.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial

namespace AlgebraicGeometry.SqrtNegT

/-- The polynomial `X ^ 2 + C X` in `(Polynomial ℂ)[X]`. -/
def definingPolynomial : Polynomial (Polynomial ℂ) :=
  (X : Polynomial (Polynomial ℂ)) ^ 2 + C (X : Polynomial ℂ)

/-- The coordinate ring obtained by adjoining a root of `definingPolynomial`. -/
abbrev coordinateRing : Type :=
  AdjoinRoot definingPolynomial

/-- The affine-line base scheme `Spec (Polynomial ℂ)`. -/
abbrev base : Scheme :=
  Spec (CommRingCat.of (Polynomial ℂ))

/-- The affine scheme with coordinate ring `coordinateRing`. -/
abbrev totalSpace : Scheme :=
  Spec (CommRingCat.of coordinateRing)

/-- The scheme morphism induced by the algebra map from `Polynomial ℂ` to `coordinateRing`. -/
def toBase : totalSpace ⟶ base :=
  Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℂ) coordinateRing))

end AlgebraicGeometry.SqrtNegT
