/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Bounded
public import ReasLib.CategoryTheory.Triangulated.TStructure.UniformlyBounded
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Uniform bounds for diagrams in a derived category

This module specializes the uniform-bound API for t-structures to the canonical t-structure on a
derived category. The bounds remain explicit data because different applications naturally use
different intervals.
-/

@[expose] public section

open CategoryTheory

universe w u v uI vI uJ vJ

namespace CategoryTheory.DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- A diagram in a derived category has uniform cohomological bounds `[a, b]` when every one of
its objects satisfies both `IsGE a` and `IsLE b`. This is the canonical-t-structure specialization
of `Triangulated.TStructure.IsUniformlyBounded` used by Lemma 13.42.3 (0G3B). -/
@[stacks 0G3B]
abbrev IsUniformlyBounded {I : Type uI} [Category.{vI} I]
    (F : I ⥤ DerivedCategory A) (a b : ℤ) : Prop :=
  Triangulated.TStructure.IsUniformlyBounded DerivedCategory.TStructure.t F a b

namespace IsUniformlyBounded

variable {I : Type uI} [Category.{vI} I]
variable {F G : I ⥤ DerivedCategory A} {a b : ℤ}

end IsUniformlyBounded

end CategoryTheory.DerivedCategory
