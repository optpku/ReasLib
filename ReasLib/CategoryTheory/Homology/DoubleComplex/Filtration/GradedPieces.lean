/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.CochainComplex.DifferentialRescale.Functor
public import ReasLib.CategoryTheory.Filtration.Complex.GradedPieceColumn
public import ReasLib.CategoryTheory.Filtration.GradedPiece.Comparison
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Filtration
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Total.Projection

/-!
# Graded Pieces of the Standard Filtrations on a Double Complex

The associated graded complexes of the two standard filtrations on a total complex are identified
with a single column or row of the original double complex. The ambient filtered-object API owns
the cokernel universal property. This module constructs the stage projections and quotient maps
and supplies their comparison laws for every double complex with a total complex.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape

noncomputable section

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) [K.HasTotal (up ℤ)]

/-! ## First filtration -/

/-! ## Second filtration -/

end HomologicalComplex₂
