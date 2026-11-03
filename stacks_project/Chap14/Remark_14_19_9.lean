/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Coskeleton.Truncation
public import ReasLib.AlgebraicTopology.SimplexCategory.Truncated.KanExtension.FiniteInstances
import StacksCheckRecall

/-!
@stack 018A

# Source-facing recall for Remark 14.19.9

The inductive textbook construction is represented canonically by right Kan extension between
arbitrary truncation levels.  This avoids making a recursively chosen stage family a second public
owner for coskeleta.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.SimplicialObject

noncomputable section

universe u v

namespace CategoryTheory

variable {C : Type u} [Category.{v} C] [HasFiniteLimits C]
variable {n m : ℕ} (h : n ≤ m)

/- The canonical right Kan extension and its universal Hom-equivalence live in the truncation
owner namespace, rather than in the one-step successor facade. -/

/- Remark 14.19.9 (1): the direct right Kan extension is the canonical version of the recursively
constructed stage `U^m`. -/

variable (U : SimplicialObject.Truncated C n)

/- The functorial comparison reduces directly to the singular restriction isomorphism. -/

/- Remark 14.19.9 (2): its universal mapping formula is the hom equivalence of the canonical
adjunction between the two truncation levels. -/

/- Remark 14.19.9 (3): the endpoint mapping formula is the ambient coskeleton adjunction. -/

end CategoryTheory
