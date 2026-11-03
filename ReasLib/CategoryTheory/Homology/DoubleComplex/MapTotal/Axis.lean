/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Homology.DoubleComplex.MapTotal
public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison

/-!
# Additive-Functor/Total Comparisons on the Coordinate Axes

The additive-functor comparison for total complexes is compatible with the canonical maps from
the zeroth row and zeroth column.  These equalities are the bridge used when a resolution
augmentation is totalized before or after applying a functor.
-/

@[expose] public section

open CategoryTheory Limits ComplexShape

noncomputable section

universe v₁ v₂ u₁ u₂

namespace HomologicalComplex₂

variable {C : Type u₁} {D : Type u₂}
  [Category.{v₁} C] [Category.{v₂} D] [Preadditive C] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]
variable {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
variable [A.HasTotal (up ℤ)]
variable [((F.mapHomologicalComplex₂ (up ℤ) (up ℤ)).obj A).HasTotal (up ℤ)]

namespace ZeroRow

namespace ToTotal

namespace Map

end Map

end ToTotal

end ZeroRow

namespace ZeroColumn

namespace ToTotal

namespace Map

end Map

end ToTotal

end ZeroColumn

end HomologicalComplex₂
