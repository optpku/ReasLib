/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Filtered.FinallySmall
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.UnivLE

/-!
# Background for sheafification of modules

This module re-exports limits and filtered colimits of modules over a fixed ring,
including preservation of filtered colimits by the forgetful functor to abelian
groups. It also re-exports the general results on preservation of finite limits
by sheafification on a Grothendieck site.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u v r w
namespace CategoryTheory.GrothendieckTopology
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
variable (R : Type r) [Ring R] [UnivLE.{max u v, w}]

end CategoryTheory.GrothendieckTopology
