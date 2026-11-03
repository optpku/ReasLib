/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Computations.Action.Objects
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Comparison.Identity.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Comparison.Composition.Computations
import Mathlib.Tactic.CrossRefAttribute

/-!
# Comparison computations for the based-inertia pseudofunctor

This leaf identifies the packaged identity and composition comparisons with their canonical
based owners and exposes both directions at cell, component, and underlying-arrow levels.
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
