/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.LocalCohomology
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.KrullDimension.Basic
public import ReasLib.RingTheory.Ideal.Quotient.Prime

/-!
# Imports for finiteness in local cohomology

This module re-exports local cohomology defined by direct limits of `Ext`,
along with associated primes of modules, localization at a prime, and the
algebra structure on adic completions. It also re-exports Krull dimension and
the construction of a prime in a quotient from a prime containing the
quotient ideal.
-/

universe u

@[expose] public section

namespace localCohomology

end localCohomology
