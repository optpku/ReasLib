/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Field.NegOnePow
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.Length
public import ReasLib.Algebra.Category.ModuleCat.Tor.Independence

/-!
# A plane intersection in a formal power series ring

In `ℂ[[x, y, z, w]]`, the ideal `(xz, xw, yz, yw)` defines the union of the
coordinate planes `x = y = 0` and `z = w = 0`. The ideal `(x - z, y - w)`
defines the diagonal plane. The two ideals provide the quotient rings for studying
the higher Tor groups of this intersection.
-/

@[expose] public section

open CategoryTheory
open scoped BigOperators

noncomputable section

namespace MvPowerSeries.HigherTorIntersection

/-- The four-variable formal power-series ring over the complex numbers. -/
abbrev PowerSeriesRing : Type :=
  MvPowerSeries (Fin 4) ℂ

/-- The first coordinate in the four-variable formal power-series ring. -/
def x : PowerSeriesRing :=
  MvPowerSeries.X (0 : Fin 4)

/-- The second coordinate in the four-variable formal power-series ring. -/
def y : PowerSeriesRing :=
  MvPowerSeries.X (1 : Fin 4)

/-- The third coordinate in the four-variable formal power-series ring. -/
def z : PowerSeriesRing :=
  MvPowerSeries.X (2 : Fin 4)

/-- The fourth coordinate in the four-variable formal power-series ring. -/
def w : PowerSeriesRing :=
  MvPowerSeries.X (3 : Fin 4)

/-- The ideal `(xz, xw, yz, yw)` defining the union of two coordinate planes. -/
def reduciblePlaneIdeal : Ideal PowerSeriesRing :=
  Ideal.span ({x * z, x * w, y * z, y * w} : Set PowerSeriesRing)

/-- The ideal `(x - z, y - w)` defining the diagonal plane. -/
def diagonalPlaneIdeal : Ideal PowerSeriesRing :=
  Ideal.span ({x - z, y - w} : Set PowerSeriesRing)

end MvPowerSeries.HigherTorIntersection
