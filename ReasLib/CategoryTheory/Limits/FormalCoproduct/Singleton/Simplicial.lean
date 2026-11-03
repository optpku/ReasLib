/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import ReasLib.CategoryTheory.Limits.FormalCoproduct.Singleton.Over

/-!
# Simplicial singleton replacements of formal coproducts

This module builds the canonical simplicial singleton-coproduct replacement and its natural map.
It also records the topology-independent degreewise relation for fixed-target formal coproducts.
-/

@[expose] public section

noncomputable section

universe w v u

namespace CategoryTheory
namespace Limits
namespace FormalCoproduct

variable {C : Type u} [Category.{v} C]

namespace Simplicial

end Simplicial

namespace Over

namespace Simplicial

end Simplicial

end Over
end FormalCoproduct
end Limits
end CategoryTheory
