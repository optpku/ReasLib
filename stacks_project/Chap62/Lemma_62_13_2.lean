/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.CyclesOnFibers.Composition.Restriction

/-!
# Open restriction of composition of families of cycles on fibres

This file records that forming the composite family `α ∘ β` commutes with
restriction to compatible opens of the source and of the intermediate scheme.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom
namespace CyclesOnFibers

/- Lemma 62.13.2: If `U ⊂ X` and `V ⊂ Y` are open and `f(U) ⊂ V`, then
`(α ∘ β)|_U` is equal to `α|_U ∘ β|_V`. -/

end CyclesOnFibers
end AlgebraicGeometry.Scheme.Hom
