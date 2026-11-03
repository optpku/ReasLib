/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Bounded.SingleFunctor.Localization

@[expose] public section

/-!
# Computation for Bounded Derived Single Objects

This module exposes component and naturality formulas for the localization
models of single objects.  The data owners remain in `Localization`.
-/

open CategoryTheory
open scoped CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory

namespace DerivedCategory.singleFunctor.compQhIso

end DerivedCategory.singleFunctor.compQhIso

namespace DerivedCategory.Plus.singleFunctor.fromHomotopy

namespace compInclusionIso

end compInclusionIso

namespace iso

end iso

end DerivedCategory.Plus.singleFunctor.fromHomotopy

namespace DerivedCategory.Minus.singleFunctor.fromHomotopy

namespace compInclusionIso

end compInclusionIso

namespace iso

end iso

end DerivedCategory.Minus.singleFunctor.fromHomotopy

namespace DerivedCategory.Bounded.singleFunctor.fromHomotopy

namespace compInclusionIso

end compInclusionIso

namespace iso

end iso

end DerivedCategory.Bounded.singleFunctor.fromHomotopy

end CategoryTheory
