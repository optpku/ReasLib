/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Successor.SimplicialSet
import StacksCheckRecall

/-!
@stack 0189

# Source-facing recall for Remark 14.19.8

The explicit matching-tuple type, its face and degeneracy maps, and its comparison with the
canonical one-step right Kan extension are owned by ReasLib.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.SimplicialObject.Truncated
open scoped Simplicial SimplexCategory.Truncated

noncomputable section

universe u

namespace CategoryTheory.SimplicialObject.Truncated

variable {n : ℕ} (U : SSet.Truncated.{u} n)
variable (V : SSet.Truncated.{u} (n + 1))
variable (i : Fin (n + 2)) (j : Fin (n + 1))
variable (x : U.obj (Opposite.op (⦋n⦌ₙ : SimplexCategory.Truncated n)))

/- Remark 14.19.8 (0189) (1): the new top degree is the type of compatible `(n + 2)`-tuples of
`n`-simplices. -/
@[stacks 0189 "Remark 14.19.8 (1)"]
#check (matching.FaceFamily.Tuple U : Type u)

/- Remark 14.19.8 (0189) (2): the top degree of the canonical one-step coskeleton is canonically
isomorphic to the explicit matching-tuple type. -/

/- Remark 14.19.8 (0189) (3): the `i`-th face is the corresponding tuple projection. -/

/- The inverse tuple classifier recovers each face map. -/

/- Remark 14.19.8 (0189) (4): the `j`-th degeneracy is a function from `n`-simplices to
compatible face tuples. -/

/- The same degeneracy formula is available in the inverse direction. -/

/- Remark 14.19.8 (0189) (5): its `i`-th coordinate is induced by the simplicial composite
`δ_i ≫ σ_j`. -/

/- Remark 14.19.8 (0189) (6): restriction and canonical one-step extension are inverse through
the universal Hom equivalence. -/
@[stacks 0189 "Remark 14.19.8 (6)"]
#check (trunc.cosk.succ.homEquiv (C := Type u) n U V :
  ((Truncated.trunc (Type u) (n + 1) n (Nat.le_succ n)).obj V ⟶ U) ≃
    (V ⟶ (trunc.cosk.succ n).obj U))

/- Remark 14.19.8 (0189) (7): maps into the tuple type represent compatible face families,
which is the construction applied to `Mor(T, U)` in an arbitrary category. -/

/- The canonical matching object has the same explicit tuple presentation. -/

/- The generic canonical one-step coskeleton is itself a reusable matching extension. -/

/- Matching objects and explicit tuples vary naturally with the truncated simplicial set. -/

end CategoryTheory.SimplicialObject.Truncated
