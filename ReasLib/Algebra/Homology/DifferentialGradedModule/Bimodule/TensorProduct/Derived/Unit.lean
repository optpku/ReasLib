/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct.Unit
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Derived.Generator
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The Regular Object under Derived Tensor

The underived tensor-unit isomorphism and the derived-tensor comparison identify the image of
the regular object with the object represented by the fixed differential graded bimodule.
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
