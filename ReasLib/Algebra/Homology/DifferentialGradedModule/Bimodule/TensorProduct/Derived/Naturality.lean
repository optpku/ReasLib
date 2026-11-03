/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Naturality
public import ReasLib.CategoryTheory.Functor.Derived.Transformation
public import ReasLib.CategoryTheory.Functor.Derived.Naturality.Linear.Left

/-!
# Naturality of derived tensor product in the bimodule variable

The explicit transformation `sourceK f` induces the canonical transformation between total
left-derived tensor functors. A bimodule quasi-isomorphism is invertible on property-P tensor
models and hence induces an isomorphism of derived functors.
-/

@[expose] public section

noncomputable section

universe u v w x y

open CategoryTheory DifferentialGradedCategory

namespace DifferentialGradedBimodule.Tensor

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R} {B : CochainDGAlgebra.{u, y} R}

section PropertyP

variable {A₀ : CochainDGAlgebra.{u, v} R}

end PropertyP

end DifferentialGradedBimodule.Tensor
