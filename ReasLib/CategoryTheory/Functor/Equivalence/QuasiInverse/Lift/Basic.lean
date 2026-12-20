/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Adjointification

/-!
# Functorial lifting through explicit quasi-inverses

This file owns the functor on functor categories induced by an explicit quasi-inverse, its
elementary computations, and preservation of equivalences.
-/

@[expose] public section

universe vA uA vB uB vE uE

namespace CategoryTheory.Functor.QuasiInverse

variable {A : Type uA} [Category.{vA} A]
variable {B : Type uB} [Category.{vB} B]
variable {F : A ⥤ B}

/-- Postcomposition with an explicitly supplied quasi-inverse, regarded as a functor between
functor categories. This is the choice-explicit owner for constructions obtained by solving an
equivalence on the codomain side. The source category is explicit because it cannot be recovered
from `e`. -/
def liftFunctor (e : QuasiInverse F) (E : Type uE) [Category.{vE} E] :
    (E ⥤ B) ⥤ (E ⥤ A) :=
  (e.adjointifyUnit.congrRight (E := E)).inverse

namespace liftFunctor

variable {E : Type uE} [Category.{vE} E]

end liftFunctor

/- Axiom audit: the lift functor is the inverse functor of mathlib's
`Equivalence.congrRight`; `sorryAx` occurs only in theorem-valued computation and equivalence
fields. -/

end CategoryTheory.Functor.QuasiInverse
