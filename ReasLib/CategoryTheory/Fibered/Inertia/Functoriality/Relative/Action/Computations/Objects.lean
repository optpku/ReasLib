/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.Action.Objects
import Mathlib.Tactic.CrossRefAttribute

/-!
# Object and `1`-cell computations for relative inertia

This leaf exposes the total-functor, object, automorphism, and arrow readouts of the
pseudo-comma relative-inertia map.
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

end

end pseudoComma
end RelativeInertia
end BasedCategory
end CategoryTheory
