/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.Comparison.Composition.Construction

import Mathlib.Tactic.CrossRefAttribute

/-!
# Composition comparison computations for pseudo-comma relative inertia

This leaf exposes objectwise, underlying-arrow, and whiskering projections
of the canonical composition comparison.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

universe u v u₁ v₁

namespace CategoryTheory.BasedCategory

open BasedCategory BasedFunctor BasedNatIso BasedNatTrans Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace RelativeInertia.pseudoComma

noncomputable section

namespace mapCompIso

end mapCompIso

namespace mapCompIso

end mapCompIso

end
end RelativeInertia.pseudoComma
end CategoryTheory.BasedCategory
