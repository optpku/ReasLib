/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.Action.Basic

/-!
# Curried bicategorical evaluation

The pseudofunctor sending a source object to point evaluation, with its unit,
composition, and coherence data. Computation rules live in
`Evaluation.Pseudofunctor.Computations`.
-/

@[expose] public section

universe wB vB uB wD vD uD

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {D : Type uD} [Bicategory.{wD, vD} D]

section Evaluation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end Evaluation

end Pseudofunctor

end CategoryTheory
