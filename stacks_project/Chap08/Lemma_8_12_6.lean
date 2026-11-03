/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Cartesian
import StacksCheckRecall

@[expose] public section

namespace CategoryTheory

/- Lemma 8.12.6 (tag 04WG): an explicitly chosen projection from the localized pushforward is
fibered and can be bundled without a local instance. -/

#check @Functor.pushforward

#check @FiberedCategoryOver.Pushforward.ProjectionChoice

#check @FiberedCategoryOver.pushforward

/- The strongly-cartesian criterion underlying Lemma 8.12.6 (tag 04WG). -/

end CategoryTheory
