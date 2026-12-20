/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.JacobsonSpace
public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.Topology.RegularLocus
public import ReasLib.AlgebraicGeometry.Scheme.Variety

/-!
# The affine plane quintic `x ^ 5 - 5 * x * y ^ 4 + 20 * y - 16` over `ℂ`

The spectrum of `ℂ[x, y] ⧸ (X 0 ^ 5 - 5 * X 0 * X 1 ^ 4 + 20 * X 1 - 16)`,
viewed as a variety over `ℂ`, together with the closed `ℂ`-point `(1, 1)`.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped AlgebraicGeometry

namespace AlgebraicGeometry.AffineQuintic

/-- The plane equation `X 0 ^ 5 - 5 * X 0 * X 1 ^ 4 + 20 * X 1 - 16` in `ℂ[x, y]`. -/
def equation : MvPolynomial (Fin 2) ℂ :=
  X 0 ^ 5 - 5 * X 0 * X 1 ^ 4 + 20 * X 1 - 16

/-- The principal relation ideal of the affine plane quintic. -/
def relationIdeal : Ideal (MvPolynomial (Fin 2) ℂ) :=
  Ideal.span {equation}

/-- The coordinate ring `ℂ[x, y] ⧸ (X 0 ^ 5 - 5 * X 0 * X 1 ^ 4 + 20 * X 1 - 16)`. -/
abbrev CoordinateRing : Type :=
  MvPolynomial (Fin 2) ℂ ⧸ relationIdeal

/-- The affine scheme `Spec (ℂ[x, y] ⧸ (X 0 ^ 5 - 5 * X 0 * X 1 ^ 4 + 20 * X 1 - 16))`. -/
def scheme : Scheme :=
  Spec (CommRingCat.of CoordinateRing)

/-- The structure morphism to `Spec ℂ` induced by `algebraMap ℂ CoordinateRing`. -/
def toBase : scheme ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ CoordinateRing))

/-- The affine plane quintic as a scheme over the field `ℂ`. -/
def over : SchemeOverField ℂ :=
  Over.mk toBase

/-- Affine coordinates of the closed `ℂ`-point `(1, 1)`. -/
def coords : Fin 2 → ℂ :=
  ![1, 1]

/-- Evaluation of `ℂ[x, y]` at the coordinates `(1, 1)`. -/
def evalAtCoords : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ :=
  aeval coords

end AlgebraicGeometry.AffineQuintic
