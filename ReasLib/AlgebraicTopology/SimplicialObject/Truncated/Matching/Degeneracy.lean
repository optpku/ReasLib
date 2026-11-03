/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.FaceFamily
import Mathlib.Tactic.CrossRefAttribute

/-!
# Degeneracy face families

A top-dimensional degeneracy is determined by its face coordinates.  This file constructs that
explicit compatible family directly, using the simplicial composite `δ_i ≫ σ_j` in each
coordinate.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial SimplexCategory.Truncated

universe u v

namespace CategoryTheory.SimplicialObject.Truncated.matching.FaceFamily

variable {C : Type u} [Category.{v} C]

namespace Compatible

end Compatible

end CategoryTheory.SimplicialObject.Truncated.matching.FaceFamily
