/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Degeneracy
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Limit
public import Mathlib.CategoryTheory.RepresentedBy
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Represented matching face families

A representation of the matching face-family presheaf selects universal face and degeneracy
maps. The canonical matching object is the specialization supplied by the matching limit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open SimplexCategory.Truncated
open scoped Simplicial SimplexCategory.Truncated

universe v u

namespace CategoryTheory.SimplicialObject.Truncated

variable {C : Type u} [Category.{v} C]

namespace matching.FaceFamily

end matching.FaceFamily

namespace matching.object

namespace representableBy

end representableBy

namespace σ

end σ

end matching.object

end CategoryTheory.SimplicialObject.Truncated
