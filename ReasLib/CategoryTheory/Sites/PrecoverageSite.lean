/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Sites.Pretopology
public import ReasLib.CategoryTheory.Sites.PrecoverageStability

/-!
# Site axioms for a precoverage

A site precoverage contains singleton isomorphisms, is stable under composition
of covering families, and admits covering pullback families. These axioms also
provide the family-level factoring-pullback capability.
-/

@[expose] public section

universe u v

namespace CategoryTheory

open Limits

namespace Precoverage

/-- A precoverage is a site when singleton isomorphisms cover, covering families
are stable under bind, covering arrows admit pullbacks, and those pullback
families cover. -/
class IsSite {C : Type u} [Category.{v} C] (J : Precoverage C) : Prop extends
    J.HasIsos, J.HasPullbacks, J.IsStableUnderBind, J.IsStableUnderPullbackArrows

end Precoverage

end CategoryTheory
