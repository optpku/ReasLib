/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.Determinant
public import ReasLib.Algebra.Homology.CochainComplex.TwoPeriodic.ModuleEnd
public import ReasLib.Algebra.Category.ModuleCat.DualNumber.Residue

/-!
# Two-periodic complexes over the dual numbers

This file constructs the acyclic two-periodic complex on the regular dual-number
module with differentials given by unit multiples of `ε` and evaluates its determinant.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped DualNumber

universe u

namespace CategoryTheory.TwoPeriodicEndomorphism.DualNumber

variable {k : Type u} [Field k]

/-- Multiplication by the unit-scaled square-zero element `aε` on the regular
dual-number module. -/
def endomorphism (a : kˣ) : Module.End k[ε] k[ε] :=
  LinearMap.lsmul k[ε] k[ε] ((algebraMap k k[ε] (a : k)) * ε)

end CategoryTheory.TwoPeriodicEndomorphism.DualNumber
