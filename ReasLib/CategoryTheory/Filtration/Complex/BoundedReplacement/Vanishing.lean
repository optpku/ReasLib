/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement
public import ReasLib.CategoryTheory.Filtration.Complex.Computation

/-!
# Bounded Filtered Replacements from Associated-Graded Vanishing

This file bridges the intrinsic replacement API for complexes in finite filtered objects to
termwise finite `FilteredComplex` objects.  It also records the source-facing formulations in
terms of vanishing associated-graded cohomology.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex

open DecreasingFilteredObject

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Replace

namespace GE

end GE

namespace LE

end LE

namespace Square

end Square

namespace Bounded

namespace Model

end Model

end Bounded

end Replace

end CategoryTheory.FilteredComplex
