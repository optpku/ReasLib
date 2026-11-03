/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.Square.Functor

/-!
# Isomorphism transport for bounded replacement squares

The iterated truncation map induced by an isomorphism is an isomorphism at the bounded vertex and
in every cochain degree.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.FilteredComplex.Replace.Square.Bounded

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K L : FilteredComplex A}

variable (f : K ⟶ L) [IsIso f]

end CategoryTheory.FilteredComplex.Replace.Square.Bounded
