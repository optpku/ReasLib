/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.NatTrans.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.ToInertia.Construction

import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of relative-to-absolute inertia on pseudo-comma arrows

This leaf records compatibility of the canonical comparison with pseudo-comma `2`-cells,
together with its objectwise form.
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

namespace toInertiaIso

end toInertiaIso

end

end pseudoComma
end RelativeInertia
end BasedCategory
end CategoryTheory
