/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Bifiltered.Complex
public import ReasLib.CategoryTheory.Filtration.Complex.Derived.InverseSystem
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Bifiltered realizations in a derived category

A bifiltered realization uses one bifiltered complex and one identification of its common
underlying complex with the target derived object. The two tower identifications and their
compatibility equations are stored symmetrically.
-/

open CategoryTheory.Limits

noncomputable section

universe t w v u

namespace CategoryTheory

namespace BifilteredComplex

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{t} A]

namespace Realization

end Realization

end BifilteredComplex

namespace BifilteredComplex.Realization

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{t} A]

end BifilteredComplex.Realization

end CategoryTheory
