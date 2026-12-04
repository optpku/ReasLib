/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Hilbert.AddPoint
public import ReasLib.AlgebraicGeometry.Hilbert.SmoothProperCurve
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Relative.SmoothCurve
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Pullback.AssociatedSheaf
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Hilbert schemes and relative effective Cartier divisors

This module gathers the Hilbert-functor and relative effective Cartier divisor
interfaces for smooth curves, including the setting of smooth proper curves and
the graph of a section used to add a point. It also re-exports the interfaces for
pulling back divisors and their associated invertible sheaves, along with
isomorphism classes.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
universe u
namespace AlgebraicGeometry.Hilbert

end AlgebraicGeometry.Hilbert
