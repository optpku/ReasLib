/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCocone
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Mapping-cone and mapping-cocone factorizations from a null-homotopy

The two canonical factorization maps are exposed as concrete data, with separate specification
lemmas.  This keeps downstream code independent of the implementation details of `desc` and
`lift` while retaining the textbook existential bridges.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

noncomputable section

universe v u

namespace CochainComplex

open HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
variable {K L M : CochainComplex C ℤ}

end CochainComplex
