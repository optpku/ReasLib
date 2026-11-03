/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Construction
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# Strict locally induced bicategories

Strictness of an ambient bicategory is inherited by its locally induced bicategory. The proof
uses the ambient representative computations from the basic construction.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory
open ObjectProperty
open scoped Bicategory

universe w v u u'

namespace Bicategory

variable {B : Type u'}

namespace LocallyInducedBicategory

variable {C : Type u} [Bicategory.{w, v} C] {F : B → C}
  {Q : HomProperty F} [Q.IsMultiplicative]

section Strict

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable [Strict C]

namespace Implementation

/- Proof strategy: apply `ObjectProperty.FullSubcategory.ext`, then use
`Strict.id_comp f.obj` in the ambient strict bicategory. -/

/- Proof strategy: apply `ObjectProperty.FullSubcategory.ext`, then use
`Strict.comp_id f.obj` in the ambient strict bicategory. -/

/- Proof strategy: apply `ObjectProperty.FullSubcategory.ext`, then use
`Strict.assoc f.obj g.obj h.obj` in the ambient strict bicategory. -/

/- Proof strategy: use `Iso.ext` and `ObjectProperty.hom_ext`, rewrite by
`leftUnitor_hom` and the ambient `Strict.leftUnitor_eqToIso`, and compare the underlying
equality morphisms with `ObjectProperty.eqToHom_hom`. -/

/- Proof strategy: use `Iso.ext` and `ObjectProperty.hom_ext`, rewrite by
`rightUnitor_hom` and the ambient `Strict.rightUnitor_eqToIso`, and compare the underlying
equality morphisms with `ObjectProperty.eqToHom_hom`. -/

/- Proof strategy: use `Iso.ext` and `ObjectProperty.hom_ext`, rewrite by
`associator_hom` and the ambient `Strict.associator_eqToIso`, and compare the underlying
equality morphisms with `ObjectProperty.eqToHom_hom`. -/

end Implementation

end Strict

end LocallyInducedBicategory

end Bicategory

end CategoryTheory
