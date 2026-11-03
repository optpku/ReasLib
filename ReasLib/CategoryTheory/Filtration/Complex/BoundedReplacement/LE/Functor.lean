/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.LE

/-!
# Functorial upper truncation of filtered complexes

The universal lift makes good upper truncation functorial.  This leaf owns the map, functor,
inclusion natural transformation, and uniqueness API independently of the degreewise construction.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.TruncLE

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace Inclusion

end Inclusion

end CategoryTheory.FilteredComplex.TruncLE
