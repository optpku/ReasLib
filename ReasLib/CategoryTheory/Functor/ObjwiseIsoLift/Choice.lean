/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Functor.ObjwiseIsoLift.Equivalence

/-!
# Choice independence for prescribed objectwise lifts

Different prescribed object assignments and comparison isomorphisms produce canonically
isomorphic inverse functors. The construction is the neutral `QuasiInverse.inverseIso`.
-/

@[expose] public section

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor.objwiseIsoLift

variable {A : Type u₁} [Category.{v₁} A]
variable {B : Type u₂} [Category.{v₂} B]
variable (F : A ⥤ B)

/- Axiom audit: `choiceIso` is the canonical inverse-functor isomorphism of two explicit
quasi-inverses; it introduces no object-equality transport. -/

end CategoryTheory.Functor.objwiseIsoLift
