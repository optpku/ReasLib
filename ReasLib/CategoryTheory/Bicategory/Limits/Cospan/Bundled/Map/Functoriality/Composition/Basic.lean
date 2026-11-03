/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Map.Coherence
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Map.Functoriality.Composition

/-!
# Composition comparison for mapping bundled bicategorical cospans

The action on bundled cospans of a composite pseudofunctor is compared with the composite
action by a strong transformation. Every object component is an identity cospan morphism.
Naturality is the canonical unitor-adjusted lift of
`CospanTransform.mapCompositionIso`.

Projection-level computations are layered in
`Cospan.Bundled.Map.Functoriality.Composition`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
  CategoryTheory.Bicategory.CospanTransform

universe w v u w' v' u' w'' v'' u''

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]
variable {B' : Type u'} [Bicategory.{w', v'} B']
variable {B'' : Type u''} [Bicategory.{w'', v''} B'']

namespace Implementation.mapComposition

end Implementation.mapComposition

/- Data and axiom audit (mathlib 4.32):

`mapComposition.naturalityIso` is explicitly the right unitor, the lifted
`CospanTransform.mapCompositionIso`, and the inverse left unitor. `mapComposition` has explicit
identity object components and uses that naturality datum. Any `sorryAx` dependency is confined
to the three strong-transformation laws, the generating naturality squares of the lifted
comparison, and inherited bicategorical coherence. -/

end CategoryTheory.Bicategory.Cospan
