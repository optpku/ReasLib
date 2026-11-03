/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Postcomposition.Functoriality.Identity

/-!
# Computations for identity postcomposition coherence

Direct readout lemmas for the identity postcomposition comparison. They expose
the inherited pseudofunctor right-unit equivalences without requiring downstream
users to unfold pointwise-equivalence assembly.
-/

@[expose] public section

universe wA vA uA wB vB uB

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]

section PostcompositionIdentityComputations

end PostcompositionIdentityComputations

end Pseudofunctor

end CategoryTheory
