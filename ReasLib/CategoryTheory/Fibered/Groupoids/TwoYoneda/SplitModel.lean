/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Groupoids.TwoYoneda.Presheaf

/-!
# The split co-Grothendieck model of the two-Yoneda presheaf

This file owns the reducible co-Grothendieck model and the canonical split fibred-in-groupoids
instances. Evaluation back into the original category is defined in
`TwoYoneda.Comparison.Construction`.
-/

@[expose] public section

universe v u vS uS

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable {S : Type uS} [Category.{vS} S]

namespace TwoYoneda

/- Proof strategy: unfold `splitModel`; apply
`Pseudofunctor.CoGrothendieck.forgetInGroupoids`. At a locally discrete object, reduce
`Functor.toPseudofunctor'_obj` and discharge the pointwise goal with
`presheaf.isGroupoid p`. Do not use bare `inferInstance` here, which would recurse. -/

/- Proof strategy: for splitness, use `presheaf p` itself when its universes align; otherwise
lift its value categories and use the canonical strict based-category isomorphism induced by the
lift equivalences. For groupoidality, use the preceding canonical
`splitModel.inGroupoids` instance. -/

end TwoYoneda

end CategoryTheory
