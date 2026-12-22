/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor
public import ReasLib.Algebra.Homology.CochainDGAlgebra.TensorProduct
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Composition
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Opposite
public import ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct

/-!
# Relative Tensor Products of Differential Graded Modules

The balancing quotient and its differential are defined in
`DifferentialGradedModule.TensorProduct`. Here we check the total degree of the
right action inherited from the second, bimodule factor.
-/

@[expose] public section

noncomputable section

universe u v w x y

open CategoryTheory
open CategoryTheory.MonoidalCategory
open ComplexShape
open DifferentialGradedCategory
open HomologicalComplex
open scoped DifferentialGradedCategory DifferentialGradedModule MonoidalCategory

namespace DifferentialGradedBimodule.Tensor

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R} {B : CochainDGAlgebra.{u, y} R}

/-- The total degree after applying a homogeneous right-`B` action in the second factor. -/
theorem rightDegree (p q n i : ℤ) (h : p + q = n) :
    p + (q + i) = n + i := by
  rw [← add_assoc, h]

end DifferentialGradedBimodule.Tensor
