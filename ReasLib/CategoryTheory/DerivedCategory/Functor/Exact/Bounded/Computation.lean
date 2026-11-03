/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Bounded.Restriction

/-!
# Computation for bounded restrictions of exact derived functors

The bounded restrictions of an exact derived functor are full-subcategory
lifts.  This leaf records their object, morphism, and inclusion-comparison
normal forms so downstream developments need not unfold `ObjectProperty.lift`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.ExactFunctor.Derived

variable {A : Type u₁} [Category.{v₁} A] [Abelian A] [HasDerivedCategory.{w₁} A]
variable {B : Type u₂} [Category.{v₂} B] [Abelian B] [HasDerivedCategory.{w₂} B]

namespace Plus

namespace functor

end functor

namespace compιIso

end compιIso

end Plus

namespace Minus

namespace functor

end functor

namespace compιIso

end compιIso

end Minus

namespace Bounded

namespace functor

end functor

namespace compιIso

end compιIso

end Bounded

end CategoryTheory.ExactFunctor.Derived
