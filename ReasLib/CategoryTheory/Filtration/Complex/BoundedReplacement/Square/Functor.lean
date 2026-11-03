/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.GE.Functor
public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.LE.Functor
public import ReasLib.CategoryTheory.Filtration.Complex.BoundedReplacement.Square

/-!
# Functorial bounded replacement squares

The canonical bounded vertex is the composite of upper and lower truncation functors.  Its two
comparison edges are natural transformations, so applications can map whole replacement squares
without reconstructing componentwise diagrams.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe v u

namespace CategoryTheory.FilteredComplex.Replace.Square.Bounded

variable {A : Type u} [Category.{v} A] [Abelian A]

namespace FromLE

end FromLE

namespace ToGE

end ToGE

end CategoryTheory.FilteredComplex.Replace.Square.Bounded
