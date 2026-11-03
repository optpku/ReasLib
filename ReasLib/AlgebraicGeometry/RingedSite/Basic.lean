/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.Ring.Sheaf
public import ReasLib.CategoryTheory.Sites.MorphismOfSites
public import ReasLib.CategoryTheory.Sites.Ringed.Map
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Ringed sites

This module defines ringed sites and their morphisms independently of any particular
geometric category. Module-valued constructions over a ringed site belong in the
corresponding `Algebra.Category.ModuleCat.Sheaf` modules.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w uX vX uY vY uZ vZ t

namespace RingedSite

end RingedSite

namespace RingedSite

-- The remaining `sorryAx` in the max presentation is confined to the Prop-valued
-- sheaf-composition instances supplied by `CommAlgCat.Limits`.

namespace Hom

end Hom

end RingedSite

