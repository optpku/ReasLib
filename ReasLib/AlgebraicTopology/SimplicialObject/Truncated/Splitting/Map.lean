/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Splitting.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functorial images of truncated splittings

This leaf sends chosen truncated splittings through functors preserving finite coproducts.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped SimplexCategory.Truncated

noncomputable section

universe v u v₂ u₂

namespace CategoryTheory.SimplicialObject.Truncated.Splitting

variable {C : Type u} [Category.{v} C]
variable {n : ℕ} {X : SimplicialObject.Truncated C n} 

namespace map

section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end

end map

end CategoryTheory.SimplicialObject.Truncated.Splitting
