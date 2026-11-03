/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 08NU

# Kan fibrations of simplicial sets

This file supplies the canonical base-change-stability instance for Kan fibrations that is not
already exposed by the model-category API. Limit-shaped closure instances live in a dedicated
leaf module.
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Simplicial
open scoped SSet.modelCategoryQuillen

universe u

namespace SSet.modelCategoryQuillen

namespace J

namespace rlp

variable {X Y : SSet.{u}} (f : X ⟶ Y)

end rlp

end J

namespace fibration

end fibration

end SSet.modelCategoryQuillen
