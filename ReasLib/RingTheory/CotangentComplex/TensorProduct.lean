/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.Transitivity
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tensor-product cone of André-Quillen cotangent complexes

For a ring `R` and `R`-algebras `A`, `B`, this module owns the object `E` of
`D(Mod (A ⊗[R] B))` obtained as the mapping cone of the sum of the two
transitivity maps
`L_{A/R} ⊗_A (A ⊗[R] B) ⊕ L_{B/R} ⊗_B (A ⊗[R] B) ⟶ L_{A ⊗[R] B / R}`,
together with the comparison maps filling the tensor-product diagram.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.Pretriangulated
open CochainComplex
open HomologicalComplex
open ComplexShape
open scoped TensorProduct

noncomputable section

universe u

namespace Algebra.CotangentComplex

end Algebra.CotangentComplex
