/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Bicategory.Functor.StrictPseudofunctor
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.NatTrans.Whiskering
import Mathlib.Tactic.CrossRefAttribute

/-!
# The based-inertia pseudofunctor

This file owns the universe-changing strict pseudofunctor and its ordinary pseudofunctor view.
Projection-level formulas are deliberately layered in `Strict` and `Computations`.
-/

@[expose] public section

universe u v u₁ v₁ u₁' v₁' u₂ v₂ u₂' v₂' u₃ v₃

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor BasedNatIso BasedNatTrans

variable {C : Type u} [Category.{v} C]

section InertiaPseudofunctor

open Bicategory
open scoped Bicategory

namespace Inertia

section PseudofunctorImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

end PseudofunctorImplementation

end Inertia
end InertiaPseudofunctor

end BasedCategory
end CategoryTheory
