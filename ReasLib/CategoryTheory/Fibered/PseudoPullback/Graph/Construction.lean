/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Projections
import Mathlib.Tactic.CrossRefAttribute

/-!
# Graph into an identity pseudo-pullback: construction

For a based functor `F : X ⥤ᵇ Y`, this leaf constructs the canonical graph
`X ⥤ᵇ BasedCategory.PseudoPullback F (𝟭 Y)` and records its objectwise,
morphismwise, and projection computations. The graph unit, counit, and equivalence data are
provided by the subsequent `Graph.Unit`, `Graph.Counit`, and `Graph.Equivalence` modules.
-/

@[expose] public section

universe u v uX vX uY vY

namespace CategoryTheory
namespace BasedCategory.PseudoPullback

open Functor.Fiber
open scoped BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}

noncomputable section

section GraphImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/- Proof strategy: reflexivity. This named statement supplies the proof field of the explicit
fibre object without placing a proof script inside its data constructor. -/

/- Proof strategy: unfold `CommSq`; functoriality of the identity functor and the unit laws reduce
both sides to `F.map a`. -/

/- Proof strategy: apply `PseudoPullback.hom_ext`; the components are the identity-map equations
for `X.p` and `F.toFunctor`. -/

/- Proof strategy: apply `PseudoPullback.hom_ext`; the components are the composition-map
equations for `X.p` and `F.toFunctor`. -/

/- Proof strategy: use functor extensionality; `graphObj` stores `X.p.obj x` and `graphMap` stores
`X.p.map a` as their base components. -/

end Implementation

end GraphImplementation

/- Proof strategy: unfold `graph`, its explicit object constructor, and `baseObj`. -/

/- Proof strategy: unfold `graph`, its explicit object constructor, and `fstObj`. -/

/- Proof strategy: unfold `graph`, its explicit object constructor, and `sndObj`. -/

/- Proof strategy: unfold `graph`, its explicit object constructor, and `comparison`. -/

/- Proof strategy: unfold `graph`, its explicit morphism constructor, and `baseMap`. -/

/- Proof strategy: unfold `graph`, its explicit morphism constructor, and `fstMap`. -/

/- Proof strategy: unfold `graph`, its explicit morphism constructor, and `sndMap`. -/

/- Proof strategy: apply based-functor extensionality and use `graph.obj.fst` and
`graph.map.fst`. -/

/- Proof strategy: apply based-functor extensionality and use `graph.obj.snd` and
`graph.map.snd`. -/

end

end BasedCategory.PseudoPullback
end CategoryTheory
