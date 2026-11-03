/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Split.Category
import Mathlib.Tactic.CrossRefAttribute

/-!
# Morphism properties for split truncated simplicial types

This module detects injectivity, surjectivity, and bijectivity degreewise on the distinguished
summands of split truncated simplicial objects in `Type`.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped SimplexCategory.Truncated

universe u

namespace CategoryTheory.SimplicialObject.Truncated.Split.Hom

variable {n : ℕ}

end CategoryTheory.SimplicialObject.Truncated.Split.Hom
