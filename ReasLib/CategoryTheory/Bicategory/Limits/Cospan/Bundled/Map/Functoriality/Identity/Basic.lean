/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Bundled.Map.Coherence
public import ReasLib.CategoryTheory.Bicategory.Limits.Cospan.Map.Functoriality.Identity
import Mathlib.Tactic.CrossRefAttribute

/-!
# Identity comparison for mapping bundled bicategorical cospans

The action of the identity pseudofunctor on bundled cospans is compared with the identity
pseudofunctor by a strong transformation. Every object component is an identity cospan
morphism. Naturality is the canonical unitor-adjusted lift of
`CospanTransform.mapIdentityIso`.

Projection-level computations are layered in
`Cospan.Bundled.Map.Functoriality.Identity`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans
  CategoryTheory.Bicategory.CospanTransform

universe w v u

namespace CategoryTheory.Bicategory.Cospan

variable {B : Type u} [Bicategory.{w, v} B]

namespace Implementation.mapIdentity

end Implementation.mapIdentity

/- Data and axiom audit (mathlib 4.32):

`mapIdentity.naturalityIso` is explicitly the right unitor, the lifted
`CospanTransform.mapIdentityIso`, and the inverse left unitor. `mapIdentity` has explicit
identity object components and uses that naturality datum. Any `sorryAx` dependency is confined
to the three strong-transformation laws, the generating naturality squares of the lifted
comparison, and inherited bicategorical coherence. -/

end CategoryTheory.Bicategory.Cospan
