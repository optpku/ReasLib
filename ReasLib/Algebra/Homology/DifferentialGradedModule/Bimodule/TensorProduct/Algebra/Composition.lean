/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction
public import ReasLib.Algebra.Homology.CochainDGAlgebra.TensorProduct
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Algebra
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Composition
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Regular

/-!
# Composition of Algebra-Tensor DG Bimodules

This file owns the ordinary differential graded data underlying composition of the canonical
algebra-tensor bimodules.  It constructs the literal triple tensor, the balanced contraction of
the two middle algebra factors, and its images as bimodule, right-module, and homotopy-category
morphisms.  Derived comparison maps belong to the separate derived-composition layer.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open ComplexShape
open DifferentialGradedCategory
open HomologicalComplex
open scoped DifferentialGradedCategory TensorProduct

namespace DifferentialGradedBimodule.Tensor.AlgebraTensor

variable {R : Type u} [CommRing R]

end DifferentialGradedBimodule.Tensor.AlgebraTensor
