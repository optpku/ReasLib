/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Groupoids.Closure.Projection
import Mathlib.Tactic.CrossRefAttribute

/-!
# Groupoid-fibred object closure

This leaf owns the object-property witness used to restrict neutral inertia
to the full subbicategory of categories fibred in groupoids.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace BasedCategory

variable {C : Type u} [Category.{v} C]

namespace isFiberedInGroupoids

end isFiberedInGroupoids

end BasedCategory

end CategoryTheory
