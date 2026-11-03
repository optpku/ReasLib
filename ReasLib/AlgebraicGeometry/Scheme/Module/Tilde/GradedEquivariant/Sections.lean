/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.DirectSum.Finsupp
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.IsTensorProduct
public import ReasLib.Algebra.Module.Graded.Left.Category
public import ReasLib.AlgebraicGeometry.Scheme.Module.Tilde.GradedEquivariant
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra

/-!
# Graded global sections of equivariant affine modules

This module constructs the weight decomposition on the global sections of a quasi-coherent
module equivariant for the multiplicative-group action associated to an integral grading.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry Algebra.TensorProduct.Right ChangeOfRings DirectSum MonObj
  MonoidalLeftAction TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.GradedSpec.EquivariantSections

variable {A : Type u} [CommRing A] (𝒜 : ℤ → Submodule ℤ A) [GradedAlgebra 𝒜]

end AlgebraicGeometry.GradedSpec.EquivariantSections
