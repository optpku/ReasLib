/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.MvPowerSeries.Derivation
public import ReasLib.RingTheory.Extension.Cotangent.ExtOne
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Inverse

/-!
# Power series, ideal quotients, and cotangent extensions

This module re-exports the formal differentiation and inversion imports for
multivariate power series together with ideal quotient operations and
finite-dimensional linear algebra. It also re-exports the cokernel models
for the first extension group of the naive cotangent complex.
-/

@[expose] public section

universe u

open IsLocalRing
open RingHom.SquareZeroExtension

namespace MvPowerSeries.Hypersurface

end MvPowerSeries.Hypersurface
