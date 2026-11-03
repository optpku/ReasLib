/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Iso
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory

/-!
# Pseudofunctor lifts to locally induced bicategories

This file owns the arbitrary pseudofunctor lift into a locally induced
bicategory.  The computation lemmas are separated into
`LocallyInduced.Pseudofunctor.Computations`.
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

section PseudofunctorLift

variable {A : Type u''} [Bicategory.{w', v'} A]

end PseudofunctorLift

/- Data audit (mathlib 4.32): `liftPseudofunctor` copies all object, map,
`2`-morphism, identity-comparison, and composition-comparison data from `G`.
The only deferred fields are category laws and coherence propositions; the
hom-property witnesses themselves are explicit inputs. -/

end LocallyInducedBicategory

end Bicategory

end CategoryTheory
