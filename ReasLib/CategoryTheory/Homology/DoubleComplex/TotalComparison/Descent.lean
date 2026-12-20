/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.CategoryTheory.Homology.DoubleComplex.TotalComparison

/-!
# Comparison Maps from a Total Complex to an Axis

This file constructs the maps dual in direction to the axis-to-total comparisons in
`DoubleComplex/TotalComparison`.  A map out of the zeroth row or zeroth column extends over the
coproduct total precisely when it kills the differential entering that axis.
-/

@[expose] public section

open CategoryTheory ComplexShape HomologicalComplex
open scoped HomologicalComplex₂

noncomputable section

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Preadditive C]

namespace ZeroColumn

namespace FromTotal

/-- The degree-`n` component of the map from a total complex to its zeroth column. -/
noncomputable def component
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] (f : A.zeroColumn ⟶ K) (n : ℤ) :
    (A.total (up ℤ)).X n ⟶ K.X n :=
  A.totalDesc fun p q h ↦
    if hp : p = 0 then
      (HomologicalComplex₂.XXIsoOfEq C (up ℤ) (up ℤ) A hp rfl).hom ≫
        f.f q ≫
          (K.XIsoOfEq
            (Eq.trans (Int.zero_add q).symm
              (Eq.trans (congrArg (fun p : ℤ ↦ p + q) hp).symm h))).hom
    else
      0

end FromTotal

end ZeroColumn

namespace ZeroRow

namespace FromTotal

/-- The degree-`n` component of the map from a total complex to its zeroth row. -/
noncomputable def component
    {K : CochainComplex C ℤ} {A : HomologicalComplex₂ C (up ℤ) (up ℤ)}
    [A.HasTotal (up ℤ)] (f : A.zeroRow ⟶ K) (n : ℤ) :
    (A.total (up ℤ)).X n ⟶ K.X n :=
  ((A.totalFlipIso (up ℤ)).inv).f n ≫ ZeroColumn.FromTotal.component f n

end FromTotal

end ZeroRow

end HomologicalComplex₂
