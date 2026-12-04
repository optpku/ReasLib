/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.IdealSheaf
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.MeromorphicSection
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.OrderOfVanishing
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.Prime.PointClosure
public import ReasLib.AlgebraicGeometry.Scheme.Module.Invertible.MeromorphicSection.OfGlobal
public import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Effective Cartier divisors and Weil divisors

This module re-exports ideal-sheaf presentations of effective Cartier divisors and the
description of prime divisors by point closures. It also exports orders of vanishing along
prime divisors and the construction of Weil divisors from nonzero meromorphic sections,
including the passage from global sections to meromorphic sections.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TopCat.Presheaf
open scoped nonZeroDivisors

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsNoetherian X] [IsIntegral X]

end AlgebraicGeometry.Scheme
