/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Based.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Construction from relative inertia to absolute inertia

This leaf owns the canonical based functor which forgets the relative-kernel
condition. Its object and morphism formulas are exposed separately by
`ToInertia.Computations`.
-/

@[expose] public section

universe u v u₁ v₁ u₁' v₁'

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor BasedNatIso BasedNatTrans

variable {C : Type u} [Category.{v} C]

section ToInertia

variable {X : BasedCategory.{v₁, u₁} C} {Y : BasedCategory.{v₁', u₁'} C}

/- Proof strategy: unfold the relative- and absolute-inertia projections; both sides map an
inertia object and morphism through X.p. -/

end ToInertia

end BasedCategory
end CategoryTheory
