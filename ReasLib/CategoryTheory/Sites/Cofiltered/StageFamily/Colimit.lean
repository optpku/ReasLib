/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cofiltered.Colimit.SheafPullback
public import ReasLib.CategoryTheory.Sites.Cofiltered.StageFamily

/-!
# Colimit sheaves of compatible stage families

This layer extends a `CofilteredSiteDiagram.StageFamily` to the explicit
colimit site.  The stage-family data and the colimit-site pullback comparison
are owned by lower layers; this file supplies their reusable assembly and the
set-valued section comparison of Lemma 7.18.4.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open CategoryTheory.Limits
open Opposite

universe u uI uC vC w

namespace CategoryTheory

namespace CofilteredSiteDiagram

namespace StageFamily

namespace Section

end Section

end StageFamily

end CofilteredSiteDiagram

end CategoryTheory
