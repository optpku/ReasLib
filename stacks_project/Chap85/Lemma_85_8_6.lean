/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.CategoryTheory.Sites.Simplicial.Cohomology
public import ReasLib.CategoryTheory.Sites.Grothendieck.Cohomology

/-!
# Lemma 85.8.6

In Situation 85.3.3, for `U` in `C_n` and `F` in `Ab(C_total)`, objectwise
cohomology `H^p(U, F)` on `C_total` (with `U` viewed in `C_total`) agrees with
`H^p(U, g_n⁻¹ F)` on `C_n`.
-/

@[expose] public section

open CategoryTheory Opposite

noncomputable section

universe u v w

namespace CategoryTheory.SimplicialSites

/- Lemma 85.8.6: cohomology over a stage object agrees with cohomology after
restriction to the stage in case A of Situation 85.3.3. -/

end CategoryTheory.SimplicialSites

namespace CategoryTheory.Grothendieck

/- The same comparison in case B of Situation 85.3.3. -/

end CategoryTheory.Grothendieck
