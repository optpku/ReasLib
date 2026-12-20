/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Kaehler.Basic
public import ReasLib.RingTheory.FittingIdeal.Basic

/-!
# The dual-number line `k[ε][x] / (ε x)`

Coordinate ring of the family `k[ε] → k[ε][x] / (ε x)` and its relative
Kähler differential Fitting ideals.
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped DualNumber FittingIdeal

universe u

namespace DualNumbersOmega

/-- The relation polynomial `ε X` in `(k[ε])[X]`. -/
def relation (k : Type u) [CommRing k] : Polynomial (k[ε]) :=
  C (ε : k[ε]) * X

/-- The coordinate ring `k[ε][x] / (ε x)`. -/
abbrev coordRing (k : Type u) [CommRing k] : Type u :=
  AdjoinRoot (relation k)

/-- The image of `ε` in `DualNumbersOmega.coordRing k`. -/
def eps (k : Type u) [CommRing k] : coordRing k :=
  algebraMap (k[ε]) (coordRing k) ε

/-- The class of the indeterminate `x` in `DualNumbersOmega.coordRing k`. -/
def x (k : Type u) [CommRing k] : coordRing k :=
  AdjoinRoot.root (relation k)

end DualNumbersOmega
