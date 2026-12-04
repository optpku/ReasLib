/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.AdicCompletion.Algebra
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Basic
public import ReasLib.AlgebraicGeometry.RationalSingularity.SpecialFiberIdeal
public import ReasLib.RingTheory.Normal.RationalSingularity

/-!
# Imports for blowups and rational singularities

This module brings together the scheme blowup interface and the imports for
rational singularities of normal local rings and for ideals of special fibers.
It also re-exports the algebra of adic completion.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace AlgebraicGeometry.IsBlowup

end AlgebraicGeometry.IsBlowup
