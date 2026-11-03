/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import ReasLib.CategoryTheory.Sites.Cofiltered.ColimitTopology
public import ReasLib.CategoryTheory.Sites.MorphismOfSites

/-!
# Sheaf pullback along a cofiltered colimit cocone

This leaf owns the coefficient-category-generic comparison between pullback
along a stage transition and pullback along the corresponding colimit cocone
functor.  It assumes only the three adjunction capabilities actually used by
the comparison; constructions from weak sheafification and Kan extensions
belong in higher capability owners.
-/

@[expose] public section

noncomputable section

open CategoryTheory

universe uI uC vC w

namespace CategoryTheory

namespace CofilteredSiteDiagram

namespace ColimitPullback

end ColimitPullback

end CofilteredSiteDiagram

end CategoryTheory
