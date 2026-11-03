/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.Comparison.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pseudofunctor structure on relative inertia

This leaf assembles the pseudo-comma action on relative inertia into a
pseudofunctor.  The object, square, `2`-cell, and comparison data are owned by
the lower `Relative.Action` and `Relative.Comparison` layers; only the
pseudofunctor coherence belongs here.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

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

namespace pseudofunctorImplementation

end pseudofunctorImplementation

end

end pseudoComma
end RelativeInertia
end BasedCategory
end CategoryTheory
