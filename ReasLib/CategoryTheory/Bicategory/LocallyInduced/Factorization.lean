/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.LocalProperties
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Lift
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Pseudofunctor

/-!
# Factorization API for locally induced bicategories

The canonical inclusions and strict lifts form strict factorizations after
forgetting their proof-valued hom-property witnesses.  This leaf packages those
factorizations and the local fully-faithful facts needed to transport `2`-cell
arguments without unfolding strict pseudofunctor structures.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open ObjectProperty
open scoped Bicategory

universe w v u u' w' v' u''

namespace Bicategory

variable {B : Type u'}

namespace LocallyInducedBicategory

variable {C : Type u} [Bicategory.{w, v} C] {F : B → C}
  {Q : HomProperty F} [Q.IsMultiplicative]

section Inclusion

end Inclusion

section Lift

variable {A : Type u''} [Bicategory.{w', v'} A]

end Lift

section PropertyInclusion

variable {R : HomProperty F} [R.IsMultiplicative]

variable {S : HomProperty F} [S.IsMultiplicative]

end PropertyInclusion

section Forget

/- Proof strategy: identify the hom functor with the full-subcategory inclusion
`(Q X Y).ι`, then use `(Q X Y).fullyFaithfulι.full`. -/

/- Proof strategy: identify the hom functor with `(Q X Y).ι`, then use
`(Q X Y).fullyFaithfulι.faithful`. -/

/- Proof strategy: supply `forget.mapFunctor.full X Y` and
`forget.mapFunctor.faithful X Y` at each pair of objects. -/

variable {R : HomProperty F} [R.IsMultiplicative]

end Forget

end LocallyInducedBicategory

end Bicategory

end CategoryTheory
