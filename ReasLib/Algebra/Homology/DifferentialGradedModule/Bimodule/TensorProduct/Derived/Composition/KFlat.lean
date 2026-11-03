/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.KFlat
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor.KFlat
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Composition.AlgebraTensor
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Composition.GroundTensor

/-!
# K-Flat Criteria for Composed Derived Tensor Functors

This leaf collects the K-flat specializations of the algebra-tensor and ground-ring comparison
APIs. The generic composition layer does not depend on K-flatness.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory

namespace DifferentialGradedBimodule.Tensor.Derived

variable {R : Type u} [CommRing R]

namespace GroundTensor

end GroundTensor

end DifferentialGradedBimodule.Tensor.Derived
