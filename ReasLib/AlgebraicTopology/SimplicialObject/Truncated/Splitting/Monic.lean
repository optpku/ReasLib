/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Splitting.Construction
public import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.Tactic.CrossRefAttribute

/-!
# Monic splittings of truncated simplicial objects

This module records when the chosen summands of a truncated splitting represent subobjects and
exposes both typeclass-driven and proof-form witnesses of splitness.
-/

@[expose] public section

open CategoryTheory Opposite Simplicial
open scoped SimplexCategory.Truncated

noncomputable section

universe v u

namespace CategoryTheory.SimplicialObject.Truncated

variable {C : Type u} [Category.{v} C]

namespace Splitting

variable {n : ℕ} {X : SimplicialObject.Truncated C n} 

end Splitting

namespace Splitting

end Splitting

end CategoryTheory.SimplicialObject.Truncated
