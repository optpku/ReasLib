/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Construction
public import ReasLib.CategoryTheory.Bicategory.LocallyInduced.Morphisms
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory

/-!
# Inclusions and lifts for locally induced bicategories

The canonical inclusion forgets hom-property witnesses. A strict pseudofunctor into the ambient
induced bicategory lifts precisely when all of its mapped `1`-morphisms satisfy the selected
hom property. Local full faithfulness of the canonical inclusions is recorded separately in
`LocallyInduced.Factorization`.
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

section InclusionAndLift

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

variable {A : Type u''} [Bicategory.{w', v'} A]

namespace Implementation.Lift

/- Proof strategy: apply `ObjectProperty.hom_ext` and project `G.map₂_id f` to the ambient
`2`-morphism. -/

/- Proof strategy: apply `ObjectProperty.hom_ext` and project `G.map₂_comp η θ` to the ambient
`2`-morphism. -/

/- Proof strategy: apply `ObjectProperty.FullSubcategory.ext`; obtain the ambient equality by
applying `congrArg InducedBicategory.Hom.hom` to `G.map_id X`. -/

/- Proof strategy: apply `ObjectProperty.FullSubcategory.ext`; obtain the ambient equality by
applying `congrArg InducedBicategory.Hom.hom` to `G.map_comp f g`. -/

/- Proof strategy: combine `mapComp G map_mem (𝟙 X) f` with `mapId G map_mem X`. -/

/- Proof strategy: combine `mapComp G map_mem f (𝟙 Y)` with `mapId G map_mem Y`. -/

/- Proof strategy: apply `ObjectProperty.hom_ext`, project the left-unitor coherence of `G`,
and use the named identity/composition transport. -/

/- Proof strategy: apply `ObjectProperty.hom_ext`, project the right-unitor coherence of `G`,
and use the named composition/identity transport. -/

/- Proof strategy: apply `mapComp` first to `(f ≫ g, k)` and then to `(f, g)`, transporting
only the Prop-valued membership witnesses by full-subcategory extensionality. -/

/- Proof strategy: use the symmetric forms of `mapComp` first for `(g, k)` and then for
`(f, g ≫ k)`, again discarding only proof-field differences by extensionality. -/

/- Proof strategy: apply `ObjectProperty.hom_ext`; project the left-whiskering coherence of `G`
through `InducedBicategory.Hom₂.hom`, then remove the equality transports with the induced and
full-subcategory `eqToHom` projection lemmas. -/

/- Proof strategy: apply `ObjectProperty.hom_ext`; project the right-whiskering coherence of `G`
through `InducedBicategory.Hom₂.hom`, then remove the equality transports with the induced and
full-subcategory `eqToHom` projection lemmas. -/

/- Proof strategy: apply `ObjectProperty.hom_ext`; project the associator coherence of `G`
through `InducedBicategory.Hom₂.hom`, use `associator_hom`, and identify both named transport
equalities with the projected strict-composition transports of `G`. -/

end Implementation.Lift

variable {R : HomProperty F} [R.IsMultiplicative]

end InclusionAndLift

/- Data audit (mathlib 4.32): `ι`, `lift`, `ιOfLE`, and `forget` copy
ambient object, `1`-morphism, and `2`-morphism data explicitly. Deferred
content is confined to strict-pseudofunctor laws and coherence fields. -/

end LocallyInducedBicategory

end Bicategory

end CategoryTheory
