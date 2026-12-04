/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.CanonicalAction
public import ReasLib.AlgebraicGeometry.Scheme.DeRham.Cohomology.Pullback
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Ring.MinimalAxioms
public import Mathlib.Data.Finset.NatAntidiagonal

/-!
# Even de Rham cohomology over the rationals

This module collects the scheme-over-a-field, de Rham pullback, and iterated
degree-two action interfaces for the degreewise completion of even de Rham
cohomology over `ULift ℚ`. Finite antidiagonals index the terms of the cup
product in each total degree.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.DeRham.Rational

namespace CompletedEven

variable (X : SchemeOverField (ULift.{u} ℚ))

end CompletedEven

end AlgebraicGeometry.Scheme.DeRham.Rational
