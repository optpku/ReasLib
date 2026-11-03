/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Sites.Continuous
public import ReasLib.CategoryTheory.Sites.Family.Cohomology
public import stacks_project.Chap85.Lemma_85_15_1_Site

/-!
# Component restriction along slice inclusion of a semi-representable site

The component restriction and its objectwise cohomology comparison are owned
by the shared family cohomology library.
-/

@[expose] public section

universe w v u z

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.SemiRepresentableFamily

variable {C : Type u} [Category.{v} C]
variable (J : GrothendieckTopology C)

end CategoryTheory.SemiRepresentableFamily
