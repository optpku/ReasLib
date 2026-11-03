/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.FieldTheory.Perfect
public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.IdealSheaf
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.OpenComplement
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Smooth.Regularity
public import ReasLib.AlgebraicGeometry.Scheme.OverField.ClosedPoints
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Dimension.LocallyAlgebraic
public import ReasLib.AlgebraicGeometry.Scheme.OverField.RegularLocus
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve
public import ReasLib.AlgebraicGeometry.Scheme.Variety.Curve.ArithmeticGenus
public import ReasLib.RingTheory.Normal.RegularLocal

/-!
# Closed points of curves

This module relates regularity of the local ring at a closed point of a curve
to normality, the discrete valuation ring condition, the defining ideal
sheaf, the effective-Cartier condition, and pointwise smoothness.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.Curve.ClosedPoint

open Scheme
open Scheme.IdealSheafData
open SheafOfModules

variable {k : Type u} [Field k]

section

variable (X : Over (Spec (CommRingCat.of k))) [Curve X]

end

/- The following declarations provide the reduced closed-point ideal and its
open complement used by the punctured-curve Picard API. -/

open Scheme
open Scheme.IdealSheafData

/-- The reduced ideal sheaf of a closed singleton. -/
def closedPointIdeal {X : Scheme.{u}} (x : X) (hx : x ∈ closedPoints X) :
    X.IdealSheafData :=
  vanishingIdeal ⟨({x} : Set X), hx⟩

/-- The open complement of a closed point, namely the complement of its singleton. -/
def closedPointOpenComplement {X : Scheme.{u}} (x : X)
    (hx : x ∈ closedPoints X) : X.Opens :=
  (closedPointIdeal x hx).openComplement

end AlgebraicGeometry.Curve.ClosedPoint

namespace AlgebraicGeometry.Curve

end AlgebraicGeometry.Curve
