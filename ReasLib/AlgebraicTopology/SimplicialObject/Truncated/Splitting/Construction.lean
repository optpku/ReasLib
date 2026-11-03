/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Splitting.Index
import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 017P

# Splittings of truncated simplicial objects

This module owns chosen summands and their canonical colimit cofans. It does not impose monicity or
bundle chosen splittings into a category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open SimplexCategory SimplexCategory.Truncated SimplexCategory.Truncated.Hom
open scoped SimplexCategory.Truncated

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Truncated

variable {C : Type u} [Category.{v} C]

namespace Splitting

end Splitting

namespace Splitting

variable {n : ℕ} {X : SimplicialObject.Truncated C n} 

end Splitting

end CategoryTheory.SimplicialObject.Truncated
