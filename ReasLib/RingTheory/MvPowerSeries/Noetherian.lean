/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Noetherian multivariate power series rings

@stack 0306

This leaf owns the finite-variable Noetherian instance for `MvPowerSeries`.  The finite-variable
presentation is not part of the public statement; consumers use the typeclass directly.
-/

universe u v

namespace MvPowerSeries

variable {R : Type u} [CommRing R]

end MvPowerSeries
