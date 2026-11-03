/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Pseudofunctor.Mapping
public import ReasLib.CategoryTheory.Bicategory.Equivalence.Calculus.Composition

/-!
# Strict pseudofunctors and bicategorical equivalences

The strict specialization of the generic equivalence action. Its preservation
laws are equalities of equivalence data, unlike the mate isomorphisms needed
for arbitrary pseudofunctors.
-/

@[expose] public section

universe w v u w' v' u' w'' v'' u''

namespace CategoryTheory

open Bicategory
open scoped Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

namespace StrictPseudofunctor

variable {C : Type u'} [Bicategory.{w', v'} C]
variable {x y : B}

/- Proof strategy: unfold the strict specialization and apply
`Pseudofunctor.mapEquivalence.hom`. -/

/- Proof strategy: unfold the strict specialization and apply
`Pseudofunctor.mapEquivalence.inv`. -/

/- Proof strategy: unfold the strict specialization and apply
`Pseudofunctor.mapEquivalence.unit`. -/

/- Proof strategy: unfold the strict specialization and apply
`Pseudofunctor.mapEquivalence.counit`. -/

/- Proof strategy: unfold the strict specialization and use the generic
`Pseudofunctor.mapEquivalence.toAdjunction`. -/

section Composition

variable {D : Type u''} [Bicategory.{w'', v''} D]

end Composition

end StrictPseudofunctor

end CategoryTheory
