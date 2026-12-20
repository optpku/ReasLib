/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Category.Cat.AsSmall

/-!
# Universe resizing for Cat-valued pseudofunctors

Pseudofunctorial `AsSmall` resizing on `Cat` and the induced valuewise
resizing construction for Cat-valued pseudofunctors.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory

universe w v u

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Cat

universe uLift v₀ u₀

variable {C D E : Cat.{v₀, u₀}}

/-- The image of a natural transformation under `AsSmall` conjugation. -/
def asSmall.map₂ {F G : C ⟶ D} (η : F ⟶ G) :
    (asSmallFunctor.{uLift}).map F ⟶ (asSmallFunctor.{uLift}).map G :=
  (Functor.whiskerLeft AsSmall.down
    (Functor.whiskerRight η.toNatTrans AsSmall.up)).toCatHom₂

/- Proof strategy: unfold `asSmall.map₂` and use identity preservation for left and right
whiskering of natural transformations. -/

/- Proof strategy: unfold `asSmall.map₂` and use functoriality of natural-transformation
whiskering. -/

section AsSmallImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/- Proof strategy: pass to underlying natural transformations and combine functor whiskering
with `Cat.asSmallFunctor.map_comp`. -/

/- Proof strategy: pass to underlying natural transformations and combine functor whiskering
with `Cat.asSmallFunctor.map_comp`. -/

/- Proof strategy: evaluate on an `AsSmall` object and reduce to associativity of ordinary
functor composition. -/

/- Proof strategy: evaluate on an `AsSmall` object and use identity laws for ordinary functor
composition. -/

/- Proof strategy: evaluate on an `AsSmall` object and use identity laws for ordinary functor
composition. -/

end Implementation

end AsSmallImplementation

end Cat

namespace Pseudofunctor

universe uResize wShape vShape uShape vValue uValue

variable {J : Type uShape} [Bicategory.{wShape, vShape} J]

end Pseudofunctor

end CategoryTheory
