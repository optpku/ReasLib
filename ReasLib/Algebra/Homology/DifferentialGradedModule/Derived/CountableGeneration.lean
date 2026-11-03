/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Generator
public import ReasLib.CategoryTheory.Pretriangulated.CompactObject.CountableGeneration
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Countable Generation of Differential Graded Derived Categories

This leaf specializes the compact-generator countability criterion to the canonical derived
category of a cochain differential graded algebra.  It owns the countable-cohomology predicates
and the bridges identifying them with shifted Hom types represented by the regular module.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated DifferentialGradedCategory
open scoped DifferentialGradedCategory

universe u v

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

/-- A cochain differential graded algebra has countable cohomology when every cohomology
module has a countable underlying type. -/
@[stacks 0CRM "countable cohomology of a differential graded algebra"]
def HasCountableCohomology (A : CochainDGAlgebra.{u, v} R) : Prop :=
  ∀ n : ℤ, Countable (A.homology n)

end CochainDGAlgebra

namespace DifferentialGradedModule.Derived

variable {R : Type u} [CommRing R]

end DifferentialGradedModule.Derived
