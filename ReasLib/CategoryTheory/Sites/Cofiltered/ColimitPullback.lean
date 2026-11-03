/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Sites.Cofiltered.Colimit.SheafPullback
public import ReasLib.CategoryTheory.Sites.ExactMorphismOfSites

/-!
# Pullback sections on cofiltered colimit sites

This file owns the sectionwise filtered-colimit comparison for pulling a
set-valued sheaf from one stage of a cofiltered site diagram to its colimit
site.  The colimit category and its topology are supplied by the lower
`Cofiltered.ColimitTopology` layer.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

noncomputable section

universe u

namespace CategoryTheory

namespace CofilteredSiteDiagram

namespace ColimitPullback

end ColimitPullback

end CofilteredSiteDiagram

end CategoryTheory
