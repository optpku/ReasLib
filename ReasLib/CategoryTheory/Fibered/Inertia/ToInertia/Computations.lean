/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.ToInertia.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Computations for the relative-to-absolute inertia comparison

This leaf exposes the underlying neutral map, together with its object,
automorphism, and underlying-arrow formulas.
-/

@[expose] public section

universe u v u₁ v₁ u₁' v₁'

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor BasedNatIso BasedNatTrans

variable {C : Type u} [Category.{v} C]

section ToInertia

variable {X : BasedCategory.{v₁, u₁} C} {Y : BasedCategory.{v₁', u₁'} C}

end ToInertia

end BasedCategory
end CategoryTheory
