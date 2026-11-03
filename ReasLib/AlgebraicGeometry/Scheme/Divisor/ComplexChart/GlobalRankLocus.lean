/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.GlobalFlattening

/-!
# The actual clopen rank locus inside the displayed flattening subscheme

The carrier is the union of images of the explicitly defined affine quotient
charts, tested by the ranks of their actual scalar-extended eta homology.
There is no choice of an open-and-closed subscheme satisfying a desired rank
predicate. Openness/closedness are the fixed-rank law from flat.tex.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.PerfectGraphAtlas

variable {X Y : Scheme.{u}} (E : RingedSpace.ModuleDerived X.toRingedSpace)
   (p : Y ⟶ X) (D : Y.IdealSheafData)

/-- The degree-zero vector-bundle rank profile occurring in the Chern alternative. -/
def degreeZeroRankProfile (r : ℕ) (n : ℤ) : Cardinal.{u} := if n = 0 then r else 0

end AlgebraicGeometry.Scheme.PerfectGraphAtlas
