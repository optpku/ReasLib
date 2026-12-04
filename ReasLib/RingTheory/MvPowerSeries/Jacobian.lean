/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Matrix.MinorIdeal.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import ReasLib.RingTheory.MvPowerSeries.Derivation

/-!
# Imports for Jacobians of formal power series

This module brings together the derivation and multivariate formal power series
APIs, ideal quotients, and determinantal ideals. A determinantal ideal is generated
by the minors of a fixed size, as used in studying Jacobian matrices.
-/

@[expose] public section

noncomputable section

universe u

namespace MvPowerSeries.Jacobian

end MvPowerSeries.Jacobian
