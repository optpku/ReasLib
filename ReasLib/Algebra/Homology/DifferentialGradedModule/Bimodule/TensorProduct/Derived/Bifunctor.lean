/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Naturality
public import ReasLib.CategoryTheory.Localization.Lifting.CommShift

/-!
# Derived Tensor Product as a Bifunctor

Total derived tensor product is covariant in a bimodule. This file descends the strict
bimodule parameter once to the full derived bimodule category and exposes the localization
factorization used by all later consumers.
-/

@[expose] public section

noncomputable section

universe u v w x y

open CategoryTheory

namespace DifferentialGradedBimodule.Tensor

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R} {B : CochainDGAlgebra.{u, y} R}

end DifferentialGradedBimodule.Tensor
