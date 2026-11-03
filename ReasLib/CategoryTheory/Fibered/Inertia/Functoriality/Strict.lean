/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Pseudofunctor
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Comparison.Identity.Construction
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Comparison.Composition.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Strict-pseudofunctor computations for based inertia

This leaf exposes the object, local-functor, `1`-cell, `2`-cell, and comparison projections of
the strict based-inertia pseudofunctor.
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

namespace strictPseudofunctor

end strictPseudofunctor

end Inertia
end InertiaPseudofunctor

end BasedCategory
end CategoryTheory
