/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Based.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Setoids.Closure.Projection
public import ReasLib.CategoryTheory.Fibered.Setoids.Bicategory
import Mathlib.Tactic.CrossRefAttribute

/-!
# Setoid-fibred object closure

This leaf owns the object-property witness used to restrict neutral inertia
to the full subbicategory of categories fibred in setoids.
-/

@[expose] public section

universe u v uS vS

namespace CategoryTheory

open BasedCategory BasedFunctor

namespace BasedCategory

variable {C : Type u} [Category.{v} C]

namespace isFiberedInSetoids

end isFiberedInSetoids

end BasedCategory

end CategoryTheory
