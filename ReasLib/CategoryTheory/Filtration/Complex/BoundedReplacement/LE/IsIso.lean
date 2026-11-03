/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.LE.Functor

/-!
# Isomorphism transport for good upper truncation

The universal lift construction sends an isomorphism of filtered complexes to an isomorphism of
the truncated map and of every degree component.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v

namespace CategoryTheory.FilteredComplex.TruncLE

variable {A : Type u} [Category.{v} A] [Abelian A]
variable {K L : FilteredComplex A}

variable (f : K ⟶ L) [IsIso f]

end CategoryTheory.FilteredComplex.TruncLE
