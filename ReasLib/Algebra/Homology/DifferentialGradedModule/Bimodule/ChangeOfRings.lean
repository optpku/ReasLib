/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Composition
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy
public import ReasLib.Algebra.Category.ModuleCat.Transport
public import ReasLib.Algebra.Category.DifferentialGraded.Endomorphism
public import ReasLib.Algebra.Category.ModuleCat.TensorProduct
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Opposite
public import ReasLib.Algebra.Homology.CochainDGAlgebra.TensorProduct
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Opposite
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Composition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Functor.Equivalence.IsEquivalence.OfFaithful
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Ulift

/-!
# Extension-of-Scalars Bimodules

A DGA homomorphism `f : A ⟶ B` makes the regular right `B`-module into an `(A, B)`-bimodule.
This is the canonical kernel for tensor extension of scalars.  Keeping it as a named owner avoids
reconstructing the left action in each base-change or restriction argument.
-/

@[expose] public section

noncomputable section

universe u a b v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedBimodule.ChangeOfRings

variable {R : Type u} [CommRing R]

section Heterogeneous

variable {A : CochainDGAlgebra.{u, a} R}
variable {B : CochainDGAlgebra.{u, b} R}

/-- The regular target multiplication after applying a DGA homomorphism. -/
@[stacks 0BYZ "heterogeneous extension-of-scalars multiplication"]
def extensionMulBase (f : CochainDGAlgebra.Hom A B) (i p : ℤ) :
    A.X i →ₗ[R] B.X p →ₗ[R] B.X (i + p) :=
  (B.mul i p).comp (f.map i)

end Heterogeneous

section MaxTarget

variable {A : CochainDGAlgebra.{u, a} R}
variable {B : CochainDGAlgebra.{u, max a b} R}

end MaxTarget

section SameCarrier

variable {A B : CochainDGAlgebra.{u, v} R}

end SameCarrier

end DifferentialGradedBimodule.ChangeOfRings
