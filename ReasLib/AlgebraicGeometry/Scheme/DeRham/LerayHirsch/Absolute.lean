/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Cohomology.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
public import ReasLib.CategoryTheory.DerivedCategory.Homology.Conservative
public import ReasLib.AlgebraicGeometry.Scheme.Module.DifferentialOperator.Derived.Coefficients
public import Mathlib.AlgebraicGeometry.Fiber
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CanonicalAction
public import ReasLib.CategoryTheory.Shift.ShiftedHom.Equiv
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Imports for absolute de Rham Leray–Hirsch

This module reexports de Rham cohomology pullback and iteration of a degree-two
action in a category with shifts. It also brings together the scheme fiber,
module direct sum, and basis interfaces used in Leray–Hirsch constructions.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DerivedCategory.DerivedTensor.Right.Monoidal
open RingedSite.Hom
open AlgebraicGeometry.Scheme.DeRham.DerivedPushforward
open scoped DerivedTensorProduct MonoidalCategory TensorProduct

-- Local instance justification (defeq pin): these constructions use the canonical coefficient-site derived-category presentation and the total-derived shift comparisons required by shiftedHomMap and commShiftIso.

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.LerayHirsch

variable {X Y S : Scheme.{u}} {f : X ⟶ Y} {a : X ⟶ S} {b : Y ⟶ S}

variable (sq : CommSq f a b (𝟙 S))

end AlgebraicGeometry.Scheme.DeRham.LerayHirsch
