/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import ReasLib.CategoryTheory.Fibered.AdjointFactorization.Inclusion

/-!
# Adjunction and existence API for adjoint factorization

The final leaf states the adjunction carried by the source projection and the
source-facing factorization existence theorem.
-/

@[expose] public section

open CategoryTheory
open scoped Bicategory

universe u v w

namespace CategoryTheory.FiberedCategoryOver

variable {C : Type u} [Category.{v} C]
variable {X Y : FiberedCategoryOver.{u, v, w, w} C}

noncomputable section

namespace AdjointFactorization

/- Proof strategy: at a vertical arrow `y ⟶ F(x)`, use its comparison arrow for the unit and use
the identity comparison at `x` for the counit. Naturality is the comma-square equation, and both
triangle identities reduce componentwise to identity and associativity laws. -/

end AdjointFactorization

/- Proof strategy: take `AdjointFactorization.middle F`, `AdjointFactorization.inclusion F`,
`AdjointFactorization.toTarget F`, and `AdjointFactorization.toSource F`; use
`AdjointFactorization.inclusionFullyFaithful F`. The comparison arrows define the unit
and the identity comparisons define the counit of
`AdjointFactorization.toSource F ⊣ AdjointFactorization.inclusion F`; prove both triangle laws
componentwise, equivalently use `AdjointFactorization.nonemptyAdjunction F`. Finish with
`AdjointFactorization.toTargetIsFibered` and
`AdjointFactorization.inclusion_comp_toTarget`. -/

end

end CategoryTheory.FiberedCategoryOver
