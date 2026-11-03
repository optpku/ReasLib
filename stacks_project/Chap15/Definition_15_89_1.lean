/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Module.IdealPower.Predicate
import StacksCheckRecall

/-!
# Definition 15.89.1

@stack 05E6

An `R`-module is `I`-power torsion when every element is annihilated by a positive power of `I`.
The principal-ideal specialization is the source notion of `f`-power torsion.
-/

universe u v

section

variable {R : Type u} [CommRing R]
variable {M : Type v} [AddCommMonoid M] [Module R M]

@[stacks 05E6 "Definition 15.89.1 (1), ideal-power torsion modules"]
#check fun (I : Ideal R) ↦ (Module.IsIdealPowerTorsion I M : Prop)

end
