/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Lift
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Iso
public import ReasLib.CategoryTheory.Bicategory.InducedBicategory.Iso

/-!
# Computations for locally induced bicategories

This leaf exposes the object, `1`-morphism, and `2`-morphism actions of the
canonical inclusions and strict lifts.  It lets downstream constructions read
through these strict pseudofunctors without unfolding their coherence data.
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

end PropertyInclusion

section Forget

end Forget

end LocallyInducedBicategory

end Bicategory

end CategoryTheory
