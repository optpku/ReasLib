/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import ReasLib.Algebra.Homology.CochainComplex.Bounded.Termwise.Minus
public import ReasLib.Algebra.Homology.DerivedCategory.Perfect
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
import Mathlib.Tactic.CrossRefAttribute

/-!
# Prime residue-field homology and free models

A perfect derived module has finite-support homology after extension to a prime residue field, and
its prime-local minimal free model descends to a suitable away localization.

@stack 0BCD
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open ComplexShape
open scoped DerivedTensorWithAlgebra

universe u

-- Local instance justification (instance diamond): use the standard derived-category model only
-- for the prime-local free-model construction.
attribute [local instance] HasDerivedCategory.standard

namespace CategoryTheory.DerivedCategory.PrimeResidueField

variable {R : Type u} [CommRing R]

/-- The finite-free object property over the away localization `R_f`. -/
@[stacks 0BCD "Away finite free module property"]
abbrev awayFiniteFree (f : R) : ObjectProperty (ModuleCat (Localization.Away f)) :=
  fun M => Module.Free (Localization.Away f) M ∧ Module.Finite (Localization.Away f) M

/-- Bounded-above finite-free cochain complexes over `R_f`. -/
@[stacks 0BCD "Away bounded-above finite free complexes"]
abbrev AwayBoundedFiniteFree (f : R) :=
  CochainComplex.Minus.TermsIn (awayFiniteFree f)

end CategoryTheory.DerivedCategory.PrimeResidueField
