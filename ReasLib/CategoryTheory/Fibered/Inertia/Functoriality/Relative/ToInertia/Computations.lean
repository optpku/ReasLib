/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.ToInertia.Construction

import Mathlib.Tactic.CrossRefAttribute

/-!
# Computations for relative-to-absolute inertia on pseudo-comma arrows

This leaf exposes the underlying arrows of the canonical forward and inverse comparison
components without importing the pseudo-comma `2`-cell compatibility API.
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

namespace toInertiaIso

end toInertiaIso

end

end pseudoComma
end RelativeInertia
end BasedCategory
end CategoryTheory
