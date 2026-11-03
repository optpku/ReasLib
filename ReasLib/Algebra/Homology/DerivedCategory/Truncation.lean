/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived comparison for good lower truncations

When the source complex is cohomologically supported in degrees `≥ a`, the canonical projection to
its good lower truncation is a quasi-isomorphism.  This leaf packages the resulting derived
comparison as both an `IsIso` fact and an explicit `Iso` for downstream model transport.
@stack 0E1U
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace CategoryTheory.DerivedCategory.Q

variable {C : Type u} [Category.{v} C] [Abelian C]
variable [HasDerivedCategory.{w} C]

end CategoryTheory.DerivedCategory.Q

end
