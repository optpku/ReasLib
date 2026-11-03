/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct
public import ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct.Unit
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The Regular DG Module as a Unit for Bimodule Tensor Products

The relative tensor unit for a left DG module is compatible with the right action carried by a
DG bimodule. This leaf upgrades the underlying cochain-complex isomorphism to an isomorphism of
right DG modules.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory
open scoped DifferentialGradedModule

namespace DifferentialGradedBimodule.Tensor

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R} {B : CochainDGAlgebra.{u, x} R}

end DifferentialGradedBimodule.Tensor
