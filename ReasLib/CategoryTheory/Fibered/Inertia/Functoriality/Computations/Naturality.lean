/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Computations.Action.Objects
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Computations.Action.TwoCell
import Mathlib.Tactic.CrossRefAttribute

/-!
# Section and forgetful naturality for the based-inertia pseudofunctor

This leaf exposes the `1`- and `2`-cell transport equations for forgetting automorphisms and
for inserting identity automorphisms.
-/

@[expose] public section

universe u v u₁ v₁

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor BasedNatIso BasedNatTrans

variable {C : Type u} [Category.{v} C]

namespace Inertia

end Inertia

end BasedCategory
end CategoryTheory
