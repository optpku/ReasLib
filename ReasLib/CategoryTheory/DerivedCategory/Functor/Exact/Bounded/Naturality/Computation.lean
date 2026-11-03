/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Naturality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Computation for functorial bounded exact-derived restrictions

This leaf records the object and morphism actions of the functorial bounded
restrictions, together with the components of restricted natural
isomorphisms.  All statements specialize the generic full-subcategory
restriction API.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.ExactFunctor.Derived

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]

namespace Plus.mapFunctor

end Plus.mapFunctor

namespace Plus.mapIso

end Plus.mapIso

namespace Minus.mapFunctor

end Minus.mapFunctor

namespace Minus.mapIso

end Minus.mapIso

namespace Bounded.mapFunctor

end Bounded.mapFunctor

namespace Bounded.mapIso

end Bounded.mapIso

end CategoryTheory.ExactFunctor.Derived
