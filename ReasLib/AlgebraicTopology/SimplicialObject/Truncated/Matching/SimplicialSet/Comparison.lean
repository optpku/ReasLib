/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Representability
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.SimplicialSet.Representability
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Matching objects as matching tuples

For truncated simplicial sets, the canonical matching object is canonically isomorphic to the
explicit matching-tuple type. This file owns both the pointwise comparison and its natural
bundling over truncated simplicial sets.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial SimplexCategory.Truncated

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject.Truncated.matching.FaceFamily.Tuple

namespace representableBy

end representableBy

end CategoryTheory.SimplicialObject.Truncated.matching.FaceFamily.Tuple

namespace CategoryTheory.SimplicialObject.Truncated.matching.object

namespace tupleIso

end tupleIso

end CategoryTheory.SimplicialObject.Truncated.matching.object

namespace CategoryTheory.SimplicialObject.Truncated.matching.functor

namespace tupleIso

end tupleIso

end CategoryTheory.SimplicialObject.Truncated.matching.functor
