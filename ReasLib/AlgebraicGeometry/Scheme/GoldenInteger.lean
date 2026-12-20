/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# A golden-integer quasi-section of the localized affine line over `ℤ`

This file constructs the closed subscheme `Spec ℤ[φ]` of
`Spec (Localization.Away (X * (X - 1) * (2 * X - 1)))` whose structure
morphism to `Spec ℤ` is finite and surjective, using the affine coordinate
`φ + 1`.
-/

@[expose] public section

noncomputable section

open CategoryTheory Polynomial

namespace AlgebraicGeometry.GoldenIntegerQuasiSection

/-- The minimal polynomial `X ^ 2 - X - 1` of the golden ratio over `ℤ`. -/
def minpoly : ℤ[X] :=
  X ^ 2 - X - 1

/-- The golden-integer order `ℤ[φ] = AdjoinRoot minpoly`. -/
abbrev Order : Type :=
  AdjoinRoot minpoly

/-- The image of `X` in `Order`. -/
def phi : Order :=
  AdjoinRoot.root minpoly

/-- The affine coordinate sent to `φ + 1`. -/
def coord : Order :=
  phi + 1

/-- The inverted element `X * (X - 1) * (2 * X - 1)` of the ambient affine line. -/
def denom : ℤ[X] :=
  X * (X - 1) * (2 * X - 1)

/-- The coordinate ring `ℤ[X][1 / (X * (X - 1) * (2 * X - 1))]`. -/
abbrev CoordinateRing : Type :=
  Localization.Away denom

/-- Evaluation of polynomials in `ℤ[X]` at `coord`. -/
def evalAtCoord : ℤ[X] →+* Order :=
  (aeval coord).toRingHom

/-- The ambient localized affine line
`Spec ℤ[X][1 / (X * (X - 1) * (2 * X - 1))]`. -/
def ambient : Scheme :=
  Spec (CommRingCat.of CoordinateRing)

/-- The closed subscheme `Spec ℤ[φ]`. -/
def scheme : Scheme :=
  Spec (CommRingCat.of Order)

/-- The structure morphism `scheme ⟶ Spec ℤ`. -/
def toSpecInt : scheme ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ Order))

/-- The structure morphism of the ambient localized affine line. -/
def ambientToSpecInt : ambient ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ CoordinateRing))

end AlgebraicGeometry.GoldenIntegerQuasiSection
