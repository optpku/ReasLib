/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Sites.Family.Covering
public import Mathlib.CategoryTheory.Sites.Hypercover.Zero

/-!
# Common refinements of covering families

Two covering families on a precoverage with pullbacks admit a common covering refinement.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open Limits

namespace SemiRepresentableFamily.Over

variable {C : Type u} [Category.{v} C]
variable {J : Precoverage C} [J.HasPullbacks] [J.IsStableUnderBaseChange]
  [J.IsStableUnderComposition]

end SemiRepresentableFamily.Over
end CategoryTheory
