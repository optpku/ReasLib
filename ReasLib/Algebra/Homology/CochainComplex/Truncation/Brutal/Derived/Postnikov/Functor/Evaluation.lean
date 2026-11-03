/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.Truncation.Brutal.Derived.Postnikov.Functor.Basic
public import ReasLib.CategoryTheory.Pretriangulated.PostnikovSystem.Tower.Functor.Evaluation

/-!
# Evaluation of Functorial Finite Brutal Postnikov Systems

This leaf identifies row, auxiliary-object, and triangle evaluation after finite brutal
restriction with evaluation of the underlying sequential Postnikov tower.
-/

@[expose] public section

open CategoryTheory.Pretriangulated
open DerivedCategory

noncomputable section

universe w v u

namespace CategoryTheory.CochainComplex.Brutal.Derived.Postnikov.Finite

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

end CategoryTheory.CochainComplex.Brutal.Derived.Postnikov.Finite
