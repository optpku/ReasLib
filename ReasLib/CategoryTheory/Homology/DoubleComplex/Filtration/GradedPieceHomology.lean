/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.HomologicalComplex.DifferentialRescale
public import Mathlib.CategoryTheory.Center.Linear
public import ReasLib.Algebra.Homology.HomologicalComplex.DifferentialRescale.Homology
public import ReasLib.CategoryTheory.Filtration.Complex.GradedPieceColumn
public import ReasLib.CategoryTheory.Filtration.GradedPiece.Comparison
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Filtration
public import ReasLib.CategoryTheory.Homology.DoubleComplex.Total.Projection

/-!
# Homology of the Standard Filtration Graded Pieces

This file passes the complex-level graded-piece comparisons for the two standard filtrations to
homology.  The first comparison includes the normalization which removes the total-complex sign
from representatives; the second comparison is induced directly by the flipped-row isomorphism.
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (K : HomologicalComplex₂ C (up ℤ) (up ℤ)) [K.HasTotal (up ℤ)]

/-- The self-inverse sign correction which turns the degreewise rescaling comparison into the
representative-preserving identification used on the first page. -/
noncomputable def First.GradedPiece.Homology.normalizationIso (p q : ℤ) :
    (K.X p).homology q ≅ (K.X p).homology q :=
  (p * q).negOnePow • Iso.refl _

end HomologicalComplex₂
