/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Opposite
public import ReasLib.Algebra.Homology.CochainDGAlgebra.TensorProduct
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Enveloping Differential Graded Algebras

The enveloping DGA of a pair `(A, B)` is the Koszul tensor product `A.opposite ⊗[R] B`.
This leaf also owns the two canonical factor maps used to restrict an enveloping module to its
left and right module structures.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory
open ComplexShape HomologicalComplex
open scoped TensorProduct

namespace CochainDGAlgebra

variable {R : Type u} [CommRing R]

namespace Enveloping

variable (A : CochainDGAlgebra.{u, v} R) (B : CochainDGAlgebra.{u, w} R)

end Enveloping

end CochainDGAlgebra
