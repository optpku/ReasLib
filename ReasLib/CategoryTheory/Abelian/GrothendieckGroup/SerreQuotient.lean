/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.GrothendieckGroup.Functor
public import ReasLib.CategoryTheory.Abelian.GrothendieckGroup.TwoPeriodic
public import ReasLib.CategoryTheory.Abelian.SerreQuotient
public import Mathlib.Algebra.Exact.Basic

/-!
# Grothendieck Groups of Serre Quotients

The Grothendieck groups of a Serre subcategory, its ambient abelian category, and the canonical
Serre quotient form the expected localization sequence.  The kernel of the first map also admits
the classical two-periodic homology description.
-/

@[expose] public section

open CategoryTheory Limits
open ComplexShape

noncomputable section

universe u v

namespace CategoryTheory.ObjectProperty.SerreClassLocalization

variable {A : Type u} [Category.{v} A] [Abelian A]
variable (P : ObjectProperty A) [P.IsSerreClass]

end CategoryTheory.ObjectProperty.SerreClassLocalization
