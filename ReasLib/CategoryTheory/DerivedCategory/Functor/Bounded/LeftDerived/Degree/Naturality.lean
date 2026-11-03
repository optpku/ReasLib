/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Functor.Bounded.LeftDerived.Comparison
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Naturality of degrees of bounded-above left-derived models

A transformation between arbitrary bounded-above left-derived models induces a transformation
between every cohomological degree functor.  This model-independent layer is suitable for
comparison and uniqueness arguments as well as canonical derived functors.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w vA vB uA uB

namespace CategoryTheory.Functor.LeftDerived.degree

variable {A : Type uA} {B : Type uB}
  [Category.{vA} A] [Category.{vB} B]
  [Abelian A] [Abelian B]
  [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]

end CategoryTheory.Functor.LeftDerived.degree
