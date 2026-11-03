/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.Quotient
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Isomorphism transport for filtered-complex quotients

Quotient and subquotient maps inherit isomorphisms from a filtered-complex isomorphism.  The
component instances are exposed explicitly because degreewise arguments are the common use case.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K L : FilteredComplex A}

variable (f : K ⟶ L) [IsIso f]
#synth IsIso (quotientMap f 0)
#synth IsIso ((quotientMap f 0).f 0)

end CategoryTheory.FilteredComplex
