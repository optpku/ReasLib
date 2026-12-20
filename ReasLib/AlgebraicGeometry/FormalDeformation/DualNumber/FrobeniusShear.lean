/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Quotient

/-!
# Frobenius shear of the dual numbers over a rational function field

Over the rational function field in characteristic two, differentiation vanishes
on the square subfield. The shear adding the derivative of the scalar coordinate
to the infinitesimal coordinate is a residue-preserving involution fixing epsilon.
Its two-element automorphism subgroup gives a smooth versal orbit quotient with
bijective differential on derivation orbits that fails Schlessinger's condition (S2).
-/

@[expose] public section

noncomputable section

open CategoryTheory TrivSqZeroExt IsLocalRing ArtinianLocalAlgCat

namespace ArtinianLocalAlgCat.FrobeniusShear

/-- The rational function field in one variable over the two-element field. -/
abbrev k := RatFunc (ZMod 2)

/-- The subfield of squares, equivalently `F₂(t²)`. -/
def squareSubfield : Subfield k := (frobenius k 2).fieldRange

/-- The base field with its canonical subfield operations and inclusion in `k`. -/
abbrev Λ := squareSubfield

/-- The transcendental generator of `k`. -/
def t : k := algebraMap (Polynomial (ZMod 2)) k Polynomial.X

/-- The ordinary rational derivative, using the normalized numerator and denominator. -/
def derivative (a : k) : k :=
  (algebraMap (Polynomial (ZMod 2)) k a.num.derivative *
      algebraMap (Polynomial (ZMod 2)) k a.denom -
    algebraMap (Polynomial (ZMod 2)) k a.num *
      algebraMap (Polynomial (ZMod 2)) k a.denom.derivative) /
    (algebraMap (Polynomial (ZMod 2)) k a.denom) ^ 2

/-- The rational derivative annihilates zero. -/
@[simp] theorem derivative_zero : derivative 0 = 0 := by
  simp [derivative]

/-- The rational derivative annihilates one. -/
@[simp] theorem derivative_one : derivative 1 = 0 := by
  simp [derivative]

/-- The derivative of the actual rational-function variable is one. -/
@[simp] theorem derivative_t : derivative t = 1 := by
  simp [derivative, t]

end ArtinianLocalAlgCat.FrobeniusShear
