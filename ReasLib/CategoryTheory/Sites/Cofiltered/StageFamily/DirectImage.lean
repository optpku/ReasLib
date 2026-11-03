/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cofiltered.StageFamily.Colimit

/-!
# Direct-image stage families on a cofiltered colimit site

This leaf packages the direct images of a sheaf on a cofiltered colimit site
as a compatible stage family.  It separates the formal transition data from
the cocone-pullback and colimit capabilities needed to form its counit
comparison.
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

namespace DirectImage

end DirectImage

end StageFamily

end CofilteredSiteDiagram

end CategoryTheory
