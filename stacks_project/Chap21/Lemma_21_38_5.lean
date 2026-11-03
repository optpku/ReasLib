/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.LowerShriek.Derived
import StacksCheckRecall

@[expose] public section

open CategoryTheory

namespace CategoryTheory.FiberedCategoryOver

/- Lemma 21.38.5 (08PC) (1): the module and abelian inverse-image functors attached to a
fibered-category morphism admit the canonical lower-shriek left adjoints. -/

/- Lemma 21.38.5 (08PC) (2): the canonical mate identifies ordinary module lower shriek
after forgetting module structure with ordinary abelian lower shriek. -/

namespace DerivedLowerShriek

/- Lemma 21.38.5 (08PC) (3): the exact derived inverse-image functors admit the canonical
derived lower-shriek left adjoints. -/

/- Lemma 21.38.5 (08PC) (4): the canonical derived mate identifies derived module lower
shriek after forgetting module structure with derived abelian lower shriek. -/

end DerivedLowerShriek

end CategoryTheory.FiberedCategoryOver
