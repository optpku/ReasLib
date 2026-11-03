/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.GE

/-!
# Functorial lower truncation of filtered complexes

The universal descent map makes good lower truncation functorial.  This leaf keeps the map,
functor, projection natural transformation, and uniqueness API separate from the explicit
degreewise construction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.TruncGE

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Projection

end Projection

end CategoryTheory.FilteredComplex.TruncGE
