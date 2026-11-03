/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import Mathlib.CategoryTheory.Equivalence

/-!
# Functors from prescribed objectwise preimages

Given a fully faithful functor `F : A ⥤ B`, an object assignment `jObj : B → A`, and
isomorphisms `X ≅ F.obj (jObj X)`, this file constructs the functorial lift with those prescribed
objects and the two comparison isomorphisms used by its universal and equivalence APIs.

This complements mathlib's `Functor.inv`: that construction chooses preimage objects from an
abstract equivalence instance, whereas `objwiseIsoLift` retains externally specified objects and
isomorphisms as concrete data.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]

variable (F : A ⥤ B)

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/- Proof strategy: apply injectivity of `F.map`, rewrite `F.map_preimage`, and simplify the
identity and inverse-isomorphism factors. -/

/- Proof strategy: apply injectivity of `F.map`, rewrite each `F.map_preimage`, reassociate, and
cancel `(i Y).hom ≫ (i Y).inv`. -/

namespace objwiseIsoLift

/- Proof strategy: unfold `objwiseIsoLift`. -/

/- Proof strategy: unfold `objwiseIsoLift`. -/

/- Proof strategy: apply injectivity of `F.map`, unfold `objwiseIsoLift`, rewrite
`F.map_preimage`, and cancel the components of `i` using the inverse laws. -/

namespace compIso

/- Proof strategy: unfold `objwiseIsoLift.compIso` and use the component computation rule for
`NatIso.ofComponents`. -/

/- Proof strategy: unfold `objwiseIsoLift.compIso` and use the inverse component computation rule
for `NatIso.ofComponents`. -/

end compIso

/- Proof strategy: for each `X : B`, choose `jObj X`; the supplied isomorphism is the witness
required by `F.EssSurj`. -/

namespace unitIso

end unitIso

end objwiseIsoLift

end CategoryTheory.Functor
