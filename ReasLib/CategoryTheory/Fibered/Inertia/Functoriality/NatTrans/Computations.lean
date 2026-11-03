/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.Map.Computations
public import ReasLib.CategoryTheory.Fibered.Inertia.Functoriality.NatTrans.Construction
import Mathlib.Tactic.CrossRefAttribute

/-!
# Computations for the local `2`-cell action of based inertia

This leaf exposes component, underlying-arrow, naturality, local-functor, and induced-isomorphism
formulas without unfolding the concrete based transformations.
-/

@[expose] public section

universe u v u₁ v₁ u₂ v₂

namespace CategoryTheory
namespace BasedCategory

open BasedCategory BasedFunctor BasedNatIso BasedNatTrans

variable {C : Type u} [Category.{v} C]

namespace Inertia

variable {X : BasedCategory.{v₁, u₁} C}
variable {Y : BasedCategory.{v₂, u₂} C}
variable {F G : X ⥤ᵇ Y}

namespace map₂

end map₂

namespace mapFunctor

end mapFunctor

namespace mapIso

end mapIso

end Inertia

end BasedCategory
end CategoryTheory
