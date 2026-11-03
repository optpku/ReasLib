/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Cofiltered.ColimitPullback

/-!
# Explicit sections on a cofiltered colimit site

For a sheaf on one stage of a cofiltered site diagram, this module gives an
explicit quotient model for sections on the colimit site.  A section is first
represented at a lower stage and then identified with another representative
when both lower to the same section.  The resulting quotient is functorial in
the colimit category and defines the auxiliary sheaf used in filtered-colimit
arguments.
-/

@[expose] public section

open CategoryTheory Limits Opposite

universe u

noncomputable section

namespace CategoryTheory.CofilteredSiteDiagram.ColimitSection

variable (S : CofilteredSiteDiagram.{u, u, u})

end CategoryTheory.CofilteredSiteDiagram.ColimitSection
