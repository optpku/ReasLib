/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Naturality
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Unit

/-!
# Naturality of the regular-object derived tensor isomorphism

The identification of derived tensoring the regular module with the underlying right derived
object is natural in the differential graded bimodule parameter.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory

namespace DifferentialGradedBimodule.Tensor

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

end DifferentialGradedBimodule.Tensor
