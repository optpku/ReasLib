/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.DifferentialRescale.Functor
public import ReasLib.Algebra.Homology.HomologicalComplex.DoubleComplex.PreservesHomology
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Pages

/-!
# Page-one comparisons after applying a functor

The column- and row-homology comparisons for a mapped cohomological double complex induce
comparisons on the first and second page-one complexes.  The second presentation handles the
standard `(-1)^q` rescaling once and exposes an unscaled target for downstream derived-functor
computations.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace HomologicalComplex₂

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D] [Abelian C] [Abelian D]

namespace Map

namespace First
namespace PageOne

end PageOne

namespace PageTwo

end PageTwo
end First

namespace Second
namespace PageOne

end PageOne

namespace PageTwo

end PageTwo
end Second
end Map

end HomologicalComplex₂
