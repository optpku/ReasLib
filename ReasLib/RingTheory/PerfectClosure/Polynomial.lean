/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.PerfectClosure
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Imports for polynomial rings and perfect closures

This module re-exports univariate polynomial coefficient formulas, arithmetic
modulo an integer, and the construction of perfect closures in prime
characteristic by adjoining iterated Frobenius roots. It also brings together
étale algebras and the flatness and unramifiedness properties of ring maps.
-/

@[expose] public section

namespace PerfectClosure

end PerfectClosure
