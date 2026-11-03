/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.InGroupoids
import StacksCheckRecall

@[expose] public section

namespace CategoryTheory

/- Lemma 8.12.7 (tag 04WH): an explicitly chosen localized pushforward projection of a category
fibred in groupoids is again fibred in groupoids. -/

#check @FiberedCategoryOver.Groupoids.Pushforward.ProjectionChoice
#check @FiberedCategoryOver.Groupoids.Pushforward.ProjectionChoice.ofRawWith

#check @FiberedCategoryOver.Groupoids.pushforward
#check @FiberedCategoryOver.Groupoids.pushforward.total

end CategoryTheory
