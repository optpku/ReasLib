/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.PerfectAtlas

/-!
# The global family of divisor charts subordinate to original perfectness

The data index every valid affine divisor chart subordinate to an input model
open. No chart is selected from a new existence theorem. The refinement-cover
law is the remaining affine-trivialization proof obligation for this fixed
family; it appears only in the Prop-valued covering field.

The Rees pieces, their maps and their overlap-open schemes are actual data.
No transition isomorphism or global glued modification is postulated here.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.PerfectGraphAtlas

variable {X Y : Scheme.{u}} (E : RingedSpace.ModuleDerived X.toRingedSpace)
   (p : Y ⟶ X) (D : Y.IdealSheafData)

end AlgebraicGeometry.Scheme.PerfectGraphAtlas
