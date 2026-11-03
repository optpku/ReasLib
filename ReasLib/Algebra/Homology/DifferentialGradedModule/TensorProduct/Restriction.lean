/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainDGAlgebra.Hom.Restriction
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Opposite
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Opposite
public import ReasLib.Algebra.Homology.DifferentialGradedModule.TensorProduct
import Mathlib.Tactic.CrossRefAttribute

/-!
# Restriction of scalars and relative tensor products

For a cochain-DGA map `φ : CochainDGAlgebra.Hom A B`, imposing the `B`-balancing relations gives a canonical map
from the tensor product of the restricted factors over `A` to their tensor product over `B`.
The left factor is represented universe-polymorphically as a right module over `B.opposite`.
-/

@[expose] public section

noncomputable section

universe u x y v w

open CategoryTheory
open scoped TensorProduct

namespace DifferentialGradedModule.TensorProduct

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R} {B : CochainDGAlgebra.{u, y} R}

-- Comparing the nested functor projections uses about 807000 heartbeats, measured with
-- `#count_heartbeats` on the declaration below.

end DifferentialGradedModule.TensorProduct
