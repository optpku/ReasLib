/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Relative.Action.LocalAction

import Mathlib.Tactic.CrossRefAttribute

/-!
# Local hom computations for relative inertia

This leaf exposes the object and morphism actions of the pseudo-comma relative-inertia hom
functor, together with mapped isomorphism projections.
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

namespace mapFunctor

end mapFunctor

namespace mapIso

end mapIso

end

end pseudoComma
end RelativeInertia
end BasedCategory
end CategoryTheory
