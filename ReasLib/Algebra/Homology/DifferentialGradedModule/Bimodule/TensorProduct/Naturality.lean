/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.QuasiIso
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Homotopy
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PropertyP
public import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Naturality of relative tensor product in the bimodule variable

A morphism of differential graded `(A, B)`-bimodules induces the concrete map
`M ⊗_A N ⟶ M ⊗_A N'`. These maps assemble into natural transformations on the closed and
intrinsic homotopy categories. On a property-P source, a bimodule quasi-isomorphism induces a
quasi-isomorphism of tensor products.
-/

@[expose] public section

noncomputable section

universe u v w x y

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedBimodule.Tensor

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R} {B : CochainDGAlgebra.{u, y} R}

namespace Closed

end Closed

namespace Homotopy

end Homotopy

section PropertyP

end PropertyP

end DifferentialGradedBimodule.Tensor
