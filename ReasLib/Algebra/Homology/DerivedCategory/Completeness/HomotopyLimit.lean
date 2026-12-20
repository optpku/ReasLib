/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Completeness
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
public import ReasLib.CategoryTheory.Linear.Ideal.Nilpotent
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived completeness of homotopy limits

@stack 091W

Derived completeness is closed under sequential homotopy limits.  Nilpotent ideal actions and
power-torsion systems are exposed as separate, reusable specializations of that closure principle.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace CategoryTheory.SequentialInverseSystem

variable {A : Type u} [CommSemiring A]
variable {C : Type v} [Category.{w} C] [Preadditive C] [Linear A C]

/-- A sequential inverse system is power torsion with respect to `I` when `I` acts nilpotently on
every stage. -/
@[stacks 091W "power-torsion inverse system"]
def IsPowerTorsion (K : SequentialInverseSystem C) (I : Ideal A) : Prop :=
  ∀ n : ℕ, I.IsNilpotentOn (K.obj (Opposite.op n))

end CategoryTheory.SequentialInverseSystem

namespace Ideal.IsNilpotentOn

variable {A : Type u} [CommRing A]

end Ideal.IsNilpotentOn

namespace CategoryTheory.DerivedCategory

variable {A : Type u} [CommRing A]

end CategoryTheory.DerivedCategory

namespace CategoryTheory.HomotopyLimit

variable {A : Type u} [CommRing A]
variable {Ksys : SequentialInverseSystem (DerivedCategory (ModuleCat.{u, u} A))}
variable {K : DerivedCategory (ModuleCat.{u, u} A)} {I : Ideal A}

end CategoryTheory.HomotopyLimit
