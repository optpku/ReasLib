/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.SelfExt
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorHom.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived.Unit
public import ReasLib.CategoryTheory.Pretriangulated.Functor.FullyFaithful
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Full Faithfulness of Derived Tensor Functors

This leaf specializes the compact-generator criterion to tensoring by a fixed DG bimodule. Its
public statements mention only the canonical derived categories, the represented bimodule
object, and the self-extension comparison induced by the left action.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedBimodule

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

namespace Tensor

end Tensor
end DifferentialGradedBimodule
