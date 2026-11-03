/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Tactic.CrossRefAttribute

/-!
# Categorical properties of one-object functors

This module reads faithfulness, fullness, full faithfulness, and equivalence of the functor
induced by a monoid homomorphism directly from the corresponding function-theoretic property.
-/

@[expose] public section

open CategoryTheory

universe v u

namespace MonoidHom

variable {M : Type u} {N : Type v} [Monoid M] [Monoid N]

namespace toFunctor

section Groups

variable {G H : Type u} [Group G] [Group H]

end Groups

end toFunctor
end MonoidHom
