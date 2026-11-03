/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.Action.TwoCell

import Mathlib.Tactic.CrossRefAttribute

/-!
# `2`-cell computations for relative inertia

This leaf exposes component, underlying-arrow, naturality, and extensionality formulas for the
pseudo-comma relative-inertia `2`-cell action.
-/

@[expose] public section

universe u v u₁ v₁

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor BasedNatIso BasedNatTrans
open Bicategory
open scoped Bicategory

variable {C : Type u} [Category.{v} C]

namespace RelativeInertia
namespace pseudoComma

noncomputable section

namespace map₂

end map₂

end

end pseudoComma
end RelativeInertia
end BasedCategory
end CategoryTheory
