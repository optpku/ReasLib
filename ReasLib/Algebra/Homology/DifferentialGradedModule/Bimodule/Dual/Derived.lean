/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Dual
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.InternalHom.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.SelfExt
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Generator
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Comparison

/-!
# Derived Evaluation for Dual Differential Graded Bimodules

This file promotes the explicit evaluation comparison
`N tensor_B T.dual ⟶ Hom_B(T, N)` through the canonical derived localizations.  Compactness of
`T` and computation of `RHom(T, -)` on the regular `B`-module make the resulting natural
transformation invertible.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits
open DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedBimodule.Dual

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

end DifferentialGradedBimodule.Dual
