/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.GlobalSections.Obstruction
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.FiniteProjectiveModel
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor

/-! # Dual obstruction complexes for global sections -/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.GlobalSections

variable {Λ : Type u} [CommRing Λ]

/-- The dual-obstruction complex `K = (N ⊗_Λ A)[-1]`, obtained by underived scalar
extension of `N` from `Λ` to `A` followed by a shift of `-1`. -/
def dualObstructionComplex (A : Type u) [CommRing A] [Algebra Λ A]
    (N : CochainComplex (ModuleCat Λ) ℤ) :
    CochainComplex (ModuleCat A) ℤ :=
  (shiftFunctor (CochainComplex (ModuleCat A) ℤ) (-1 : ℤ)).obj
    (((ModuleCat.extendScalars (algebraMap Λ A)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj N)

end AlgebraicGeometry.GroupoidsOver.GlobalSections
