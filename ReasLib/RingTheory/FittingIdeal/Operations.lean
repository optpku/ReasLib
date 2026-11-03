/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.Finset.NatAntidiagonal
public import ReasLib.RingTheory.FittingIdeal.BaseChange
public import ReasLib.RingTheory.FittingIdeal.FinitePresentation
public import ReasLib.RingTheory.FittingIdeal.Quotient
public import ReasLib.RingTheory.FittingIdeal.Support
import Mathlib.Tactic.CrossRefAttribute

/-!
# Basic operations on intrinsic Fitting ideals

This leaf records generation, direct-sum, quotient, and functorial properties of Fitting ideals.
The intrinsic ideal remains owned by `FittingIdeal.Basic`.

@stack 07ZA
-/

@[expose] public section

open scoped FittingIdeal

universe u v w

namespace FittingIdeal

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommGroup M] [Module R M] [Module.Finite R M]

variable {M' : Type w} [AddCommGroup M'] [Module R M'] [Module.Finite R M']

end FittingIdeal
