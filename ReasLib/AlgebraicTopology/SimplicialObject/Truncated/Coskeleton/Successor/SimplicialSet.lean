/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Successor
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.SimplicialSet.Comparison
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Tactic.CrossRefAttribute

/-!
@stack 0189

# Successor coskeletons of truncated simplicial sets

The top degree of the canonical one-step coskeleton of a truncated simplicial set is identified
with its explicit matching-tuple type. The comparison exposes both directions of the face and
degeneracy formulas.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial SimplexCategory.Truncated

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject.Truncated.trunc.cosk.succ.top

namespace tupleIso

namespace natIso

end natIso

end tupleIso

end CategoryTheory.SimplicialObject.Truncated.trunc.cosk.succ.top
