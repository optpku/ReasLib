/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Cartesian.Pseudofunctor.Relative.Action.Functoriality.Construction

/-!
# Functoriality computations for fibred relative inertia
-/

@[expose] public section

universe u v vS w

namespace CategoryTheory

open BasedCategory BasedFunctor
open Bicategory
open scoped Bicategory

namespace FiberedCategoryOver.RelativeInertia.pseudoComma

variable {C : Type u} [Category.{v} C]

noncomputable section

namespace mapFunctor

end mapFunctor

namespace mapIso

end mapIso

end

end FiberedCategoryOver.RelativeInertia.pseudoComma
end CategoryTheory
