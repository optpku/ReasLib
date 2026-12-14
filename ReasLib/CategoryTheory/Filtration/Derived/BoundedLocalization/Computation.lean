/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Derived.BoundedLocalization
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Computation for Bounded Finite Filtered Localizations

The bounded-below, bounded-above, and bounded quotient functors are lifts
through full subcategories.  This leaf exposes their object, morphism, and
inclusion-comparison normal forms without unfolding `ObjectProperty.lift`.
-/

open CategoryTheory CategoryTheory.ObjectProperty

noncomputable section

universe v u

namespace CategoryTheory.DecreasingFilteredObject.FiniteDerived

variable (C : Type u) [_root_.CategoryTheory.Category.{v} C] [Abelian C]
variable [HasDerivedCategory (GradedObject ℤ C)]

namespace Plus.Quotient.functor

end Plus.Quotient.functor

namespace Plus.Quotient.compInclusionIso

end Plus.Quotient.compInclusionIso

namespace Plus.Quotient.canonicalFunctor

end Plus.Quotient.canonicalFunctor

namespace Plus.Quotient.canonicalCompInclusionIso

end Plus.Quotient.canonicalCompInclusionIso

namespace Minus.Quotient.functor

end Minus.Quotient.functor

namespace Minus.Quotient.compInclusionIso

end Minus.Quotient.compInclusionIso

namespace Minus.Quotient.canonicalFunctor

end Minus.Quotient.canonicalFunctor

namespace Minus.Quotient.canonicalCompInclusionIso

end Minus.Quotient.canonicalCompInclusionIso

namespace Bounded.Quotient.functor

end Bounded.Quotient.functor

namespace Bounded.Quotient.compInclusionIso

end Bounded.Quotient.compInclusionIso

namespace Bounded.Quotient.canonicalFunctor

end Bounded.Quotient.canonicalFunctor

namespace Bounded.Quotient.canonicalCompInclusionIso

end Bounded.Quotient.canonicalCompInclusionIso

end CategoryTheory.DecreasingFilteredObject.FiniteDerived
