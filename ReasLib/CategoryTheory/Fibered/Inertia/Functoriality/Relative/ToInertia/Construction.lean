/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Naturality.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.Action.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative-to-absolute inertia comparison on pseudo-comma arrows

This leaf owns the canonical comparison for a pseudo-comma square.  Its computational
readouts and compatibility with pseudo-comma `2`-cells are layered separately.
-/

@[expose] public section

universe u v u₁ v₁

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor BasedNatIso BasedNatTrans

variable {C : Type u} [Category.{v} C]

namespace RelativeInertia
namespace pseudoComma

noncomputable section

end

end pseudoComma
end RelativeInertia
end BasedCategory
end CategoryTheory
