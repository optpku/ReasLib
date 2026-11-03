/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Splitting.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Transporting truncated splittings along isomorphisms

This leaf transports chosen splitting data along an isomorphism of truncated simplicial objects.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open scoped SimplexCategory.Truncated

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Truncated.Splitting

variable {C : Type u} [Category.{v} C]
variable {n : ℕ} {X : SimplicialObject.Truncated C n} 

namespace ofIso

end ofIso

end CategoryTheory.SimplicialObject.Truncated.Splitting
