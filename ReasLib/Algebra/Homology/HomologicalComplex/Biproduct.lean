/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Binary Biproducts of Homological Complexes

Binary biproducts lift pointwise from a preadditive category to homological complexes of any
shape.  Registering this canonical construction once also covers iterated complexes, including
double complexes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace HomologicalComplex

variable (C : Type u) [Category.{v} C] [Preadditive C]
  {ι : Type w} (c : ComplexShape ι)

end HomologicalComplex

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
variable {ι : Type w} {c : ComplexShape ι}
variable (K L : HomologicalComplex C c)
variable [∀ i, HasBinaryBiproduct (K.X i) (L.X i)]

end HomologicalComplex
