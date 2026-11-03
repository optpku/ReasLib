/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Stack.InverseImage.Existence
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
import StacksCheckRecall

@[expose] public section

/-!
# Definition 8.12.9 -- Inverse image stack

The canonical owner is `CategoryTheory.StackOver.InverseImage`. Its `sourceChoice` field fixes the
explicit bundled pushforward projection, so neither a localization choice nor the direction of
the site functor can be silently omitted from the data.
-/

namespace CategoryTheory

/- Definition 8.12.9: an inverse-image stack of `X` along `u` is an explicit pushforward source,
a target stack, and a stackification comparison between them. -/

#check @FiberedCategoryOver.Pushforward.ProjectionChoice

/- The source definition assumes a morphism of sites.  The reusable owner keeps this hypothesis
separate from the Type-valued inverse-image data, so generic pushforward consumers can work under
weaker assumptions and the source-specific continuity/flatness gate remains explicit. -/
#check @IsMorphismOfSites
#check @IsMorphismOfSites.toIsContinuous
#check @IsMorphismOfSites.toRepresentablyFlat

#check @IsMorphismOfSites.mk'

#check @IsMorphismOfSites.comp
#check @IsMorphismOfSites.toMorphismOfTopoiIn

end CategoryTheory
