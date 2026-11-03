/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.PowerSeries.Basic
public import ReasLib.RingTheory.Flatness.MittagLeffler.Pi

@[expose] public section

/-!
# Formal Power Series as Flat Mittag-Leffler Modules

Multivariate formal power series are products of copies of the coefficient ring. They are flat
over a coherent coefficient ring and Mittag-Leffler over a Noetherian coefficient ring.
-/

universe u v

namespace Module.Flat

variable {R : Type u} [CommRing R]
variable {σ : Type v}

end Module.Flat

namespace Module.MittagLeffler

variable {R : Type u} [CommRing R]
variable {σ : Type v}

end Module.MittagLeffler

namespace PowerSeries

end PowerSeries

namespace MvPowerSeries

variable {R : Type u} [CommRing R]

end MvPowerSeries
