/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.FaceFamily.Presheaf
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.SimplicialSet.Tuple
public import Mathlib.CategoryTheory.RepresentedBy
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Representability by matching tuples

Compatible face families of a truncated simplicial set are represented by its explicit matching
tuple type. The representation is natural in the truncated simplicial set.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial SimplexCategory.Truncated

universe u

namespace CategoryTheory.SimplicialObject.Truncated.matching.FaceFamily.Tuple

variable {n : ℕ} {U : SSet.Truncated.{u} n}

namespace Compatible

end Compatible

namespace functor

namespace yonedaIso

end yonedaIso

namespace yonedaIso

end yonedaIso

end functor

end CategoryTheory.SimplicialObject.Truncated.matching.FaceFamily.Tuple
