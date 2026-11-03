/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Postcomposition.Functoriality.Composition

/-!
# Computations for composition postcomposition coherence

Direct readout lemmas for the direct-to-successive postcomposition comparison.
They expose the inherited pseudofunctor composition equivalences without
requiring downstream users to unfold pointwise-equivalence assembly.
-/

@[expose] public section

universe wA vA uA wB vB uB wD vD uD wE vE uE

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {D : Type uD} [Bicategory.{wD, vD} D]
variable {E : Type uE} [Bicategory.{wE, vE} E]

section PostcompositionCompositionComputations

end PostcompositionCompositionComputations

end Pseudofunctor

end CategoryTheory
