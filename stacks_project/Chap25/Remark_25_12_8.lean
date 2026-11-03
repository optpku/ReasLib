/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Hypercovering.PresheafTarget.CoproductSingleton
import StacksCheckRecall

/-!
# Remark 25.12.8

The degreewise singleton-coproduct replacement is owned by the reusable terminal-presheaf
hypercovering API.
-/

/- Remark 25.12.8: replacing every degree of a site-level hypercovering by the singleton family
on its coproduct again gives a hypercovering when the comparison maps become isomorphisms after
sheafification. -/

/- The formal-coproduct layer owns the canonical simplicial replacement and its natural map. -/

/- The comparison-map hypothesis and the resulting simplicial object have dedicated API. -/

