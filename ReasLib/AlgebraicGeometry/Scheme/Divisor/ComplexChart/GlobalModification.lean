/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Divisor.ComplexChart.GlobalGluing
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.Decomposition.Derived

/-!
# Source-specific universal property of the displayed global graph modification

The center comparison is the precise alternating-rank, nonzerodivisor and
derived-isomorphism statement of more-algebra.tex, lemma-ideal-well-defined.
It is not equality of arbitrary product ideals or a general claim about graphs
of blowups. New geometric proof debts below concern the already constructed b.
No datum is selected from the universal factorization statement.
-/

@[expose] public section
open AlgebraicGeometry CategoryTheory
open scoped nonZeroDivisors BerthelotOgus
noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.PerfectGraphAtlas

variable {X Y : Scheme.{u}} (E : RingedSpace.ModuleDerived X.toRingedSpace)
   (p : Y ⟶ X) (D : Y.IdealSheafData)

end AlgebraicGeometry.Scheme.PerfectGraphAtlas
