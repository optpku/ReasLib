/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Exterior algebras of binary direct sums

The exterior algebra of a binary direct sum is the graded tensor product of the two exterior
algebras.  Forgetting the graded multiplication gives an explicit linear equivalence with the
ordinary tensor product.  Both directions are inherited from `CliffordAlgebra.prodEquiv`; in
particular, the inverse is data rather than a choice extracted from bijectivity.
@stack 0FJB
-/

@[expose] public section

open scoped TensorProduct

universe u v w

namespace ExteriorAlgebra

variable (R : Type u) [CommRing R]
variable (M : Type v) [AddCommGroup M] [Module R M]
variable (N : Type w) [AddCommGroup N] [Module R N]

end ExteriorAlgebra
