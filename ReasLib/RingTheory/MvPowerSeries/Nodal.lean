/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import ReasLib.RingTheory.LocalRing.Quotient
public import ReasLib.RingTheory.LocalRing.Nodal
public import ReasLib.RingTheory.MvPowerSeries.Jacobian
public import ReasLib.RingTheory.MvPowerSeries.Noetherian

/-!
# Nodal local rings and power series imports

This module re-exports the theory of nodal local rings, including the
nondegenerate quadratic relation on the two-dimensional cotangent space.
It also gathers local and Noetherian quotient theory, the minor-ideal
imports for Jacobian constructions, and the power series imports for
Noetherianity.
-/

@[expose] public section

noncomputable section

open IsLocalRing

universe u

namespace MvPowerSeries.Jacobian

end MvPowerSeries.Jacobian
