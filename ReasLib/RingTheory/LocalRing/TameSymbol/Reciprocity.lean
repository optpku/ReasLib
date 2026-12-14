/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import ReasLib.RingTheory.KrullDimension.HeightOne
public import ReasLib.RingTheory.Localization.FractionRing.HeightOne.Unit
public import ReasLib.RingTheory.LocalRing.TameSymbol.Determinant
import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Localization.Multiplicity

/-!
# Reciprocity for tame symbols at height-one primes

This file relates the global finitely supported sum of local tame-symbol orders to finite
enumerations of the exceptional height-one primes.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

universe u v

namespace TameSymbol

end TameSymbol
