/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Split.Category
import Mathlib.Tactic.CrossRefAttribute

/-!
# Functors from split truncated simplicial objects

This module exposes the forgetful functor, distinguished-summand evaluation, and the natural
inclusions of summands into degrees.
-/

@[expose] public section

open CategoryTheory Opposite Simplicial
open scoped SimplexCategory.Truncated

universe v u

namespace CategoryTheory.SimplicialObject.Truncated.Split

end CategoryTheory.SimplicialObject.Truncated.Split
