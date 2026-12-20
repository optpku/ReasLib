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

This file extends the reusable right-left relative tensor complex by the right action inherited
from the second, bimodule factor.  The balancing quotient and its differential are owned by
`DifferentialGradedModule.TensorProduct`; the declarations here retain thin compatibility names
and add only the genuinely bimodule-specific structure.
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

/-- Reindex the second balancing summand to the same total degree as the first. -/
alias balanceRightDegree := _root_.DifferentialGradedModule.TensorProduct.balanceRightDegree

/-- The total degree after applying a homogeneous right-`B` action in the second factor. -/
theorem rightDegree (p q n i : ℤ) (h : p + q = n) :
    p + (q + i) = n + i := by
  rw [← add_assoc, h]

/-- Applying a degree-`j` map in the first factor changes total degree by `j`. -/
alias mapDegree := _root_.DifferentialGradedModule.TensorProduct.mapDegree

end DifferentialGradedBimodule.Tensor
