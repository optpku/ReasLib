/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction.Derived.Opposite
public import ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct.Derived
public import ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct.Restriction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Change of scalars for relative derived tensor products

The ordinary comparison from a tensor product of restricted DG modules to the tensor product
over the target DGA is first derived in the right-module variable.  Its naturality in the left
factor then descends through the canonical localization.  The resulting `mapOver` API composes
maps living over a DGA homomorphism without exposing resolutions or localization choices.
-/

@[expose] public section

noncomputable section

universe u x v w

open CategoryTheory DifferentialGradedCategory

namespace DifferentialGradedModule.TensorProduct.Derived

variable {R : Type u} [CommRing R]
variable {A B C : CochainDGAlgebra.{u, x} R}

namespace FixedLeft

end FixedLeft

namespace LeftFactor

end LeftFactor

end DifferentialGradedModule.TensorProduct.Derived
