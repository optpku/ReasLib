/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Skeleton.Dimension
import StacksCheckRecall

/-!
@stack 018O
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

noncomputable section

universe u

namespace SSet.Truncated

variable (m : ℕ) (U : SSet.Truncated.{u} m)
variable {n : ℕ} (h : m < n) (x : ((Truncated.sk m).obj U) _⦋n⦌)

/- Lemma 14.21.4 (018O), canonical form: the left extension of an `m`-truncated simplicial set
has dimension at most `m`. -/

/- Lemma 14.21.4 (018O), pointwise form: every simplex in degree strictly above `m` is
degenerate. -/

end SSet.Truncated
