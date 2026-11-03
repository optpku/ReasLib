/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Splitting.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# The category of split truncated simplicial objects

This module bundles a chosen truncated splitting and defines morphisms preserving its
distinguished summands.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped SimplexCategory.Truncated

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Truncated

variable (C : Type u) [Category.{v} C] (n : ℕ)

namespace Split

variable {C : Type u} [Category.{v} C] {n : ℕ}

namespace Hom

section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Cat

end Cat

end

end Hom

namespace Hom

end Hom

end Split

end CategoryTheory.SimplicialObject.Truncated
