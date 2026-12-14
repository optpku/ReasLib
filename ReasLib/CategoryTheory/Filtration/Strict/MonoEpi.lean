/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Strict
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits

universe v u

noncomputable section

/-!
# Strict Monomorphisms and Epimorphisms

For a monomorphism, strictness says that the source filtration is induced.  Dually, for an
epimorphism it says that the target filtration is the quotient filtration.
-/

namespace CategoryTheory
namespace DecreasingFilteredObject.Hom

variable {C : Type u} [Category.{v} C] [HasImages C] [HasPullbacks C] [HasEqualizers C]
variable {A B : DecreasingFilteredObject C} (f : A ⟶ B)

-- Proof sketch: pull back the stagewise strictness identity along the monomorphism `f.hom`.
-- Because pullback along a mono inverts the forward-map functor on subobjects, the left side
-- becomes the source filtration stage; the right side becomes the pullback of the target stage.

-- Proof sketch: when `f.hom` is epi, `imageSubobject f.hom = ⊤`, so the stagewise strictness
-- equality becomes the statement that each target filtration stage is the image of the
-- corresponding source filtration stage under `f.hom`.

end DecreasingFilteredObject.Hom
end CategoryTheory
