/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.HomotopyLimit.Grothendieck
public import ReasLib.CategoryTheory.DerivedCategory.Limit.Sequential.Single
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived limits of degree-zero inverse systems

This leaf specializes the standard Grothendieck derived-limit model to an ordinary sequential
inverse system embedded in degree zero.  The result uses the presentation-independent homotopy
limit predicate and the reusable stagewise tower isomorphism.
@stack 0CQD
@stack 0D2L
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe w wA wSys u v

namespace CategoryTheory.DerivedLimit

variable {A : Type u} [Category.{v} A] [Abelian A]
variable [HasDerivedCategory.{wA} A]
variable [HasDerivedCategory.{wSys} (SequentialInverseSystem A)]

end CategoryTheory.DerivedLimit
