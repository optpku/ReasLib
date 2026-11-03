/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Constructions.Constant.Basic

/-!
# Mapping constant pseudofunctors

The canonical comparison between a mapped constant diagram and the constant
diagram at the mapped object.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Pseudofunctor

universe wJ vJ uJ

variable {B : Type u} [Bicategory.{w, v} B]
variable {J : Type uJ} [Bicategory.{wJ, vJ} J]

universe wC vC uC

variable {C : Type uC} [Bicategory.{wC, vC} C]

section MapConstImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/- Proof strategy: unfold both constant pseudofunctors. Their mapped `2`-cells are identities;
the remaining equation follows from naturality of `K.mapId X` and the unitors. -/

/- Proof strategy: expand the two `mapId` constraints and use the pseudofunctor identity
coherence of `K`; all remaining arrows are identities and normalize by unitor coherence. -/

/- Proof strategy: unfold the constant `mapComp` constraints, expand the composite-pseudofunctor
constraint, and reduce the resulting pasting to the `mapComp` identity laws and
associator/unitor coherence of `K`. -/

end Implementation

/- Proof strategy: unfold `mapConst` and its stored component. -/

/- Proof strategy: unfold `mapConst` and read its explicitly stored naturality isomorphism. -/

/- Data audit (mathlib 4.32): `mapConst` stores every object component and naturality
isomorphism explicitly. Its `#print axioms` report contains `sorryAx` only through the three
proof-valued strong-transformation coherence fields and coherence inherited from `const`; no
object, `1`-morphism, `2`-morphism, or isomorphism datum is selected by a proof witness. -/

end MapConstImplementation

end Pseudofunctor

end CategoryTheory
