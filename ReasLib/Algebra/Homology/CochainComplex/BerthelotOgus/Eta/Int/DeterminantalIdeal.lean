/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Tensor
public import ReasLib.Algebra.Homology.HomologicalComplex.ScalarPresentation
public import ReasLib.Algebra.Homology.CochainComplex.Bounded
public import ReasLib.Algebra.Homology.HomologicalComplex.Termwise

/-!
# Determinantal ideals for integer-indexed Berthelot-Ogus eta presentations

This file specializes the shape-independent scalar-differential presentation to consecutive
degrees of an integer-indexed cochain complex.  The presentation quotient and its Fitting ideal
are thin views of `HomologicalComplex.ScalarPresentation`.
@stack 0F7V
@stack 0GST
@stack 0GSU
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u v w

namespace CochainComplex.BerthelotOgus.Int

variable {A : Type u} [CommRing A]

/-- The map `(f, d i (i + 1))` defining the degree-`i` eta presentation. -/
@[stacks 0F7V "Berthelot-Ogus eta presentation map"]
abbrev etaPresentationMap (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ) :
    K.X i →ₗ[A] K.X i × K.X (i + 1) :=
  HomologicalComplex.ScalarPresentation.map f K i (i + 1)

/-- The quotient module presented by `(f, d i (i + 1))`. -/
@[stacks 0F7V "Berthelot-Ogus eta presentation quotient"]
abbrev etaPresentationQuotient
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ) :=
  HomologicalComplex.ScalarPresentation.quotient f K i (i + 1)

/-- The degree-`i` Berthelot-Ogus determinantal ideal.  Its definition only requires the source
term to be finite; freeness is needed only for the next term whose rank indexes the Fitting
ideal. -/
@[stacks 0F7V "Berthelot-Ogus eta determinantal ideal"]
def etaDeterminantalIdeal
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℤ) (i : ℤ)
    [Module.Finite A (K.X i)]
    [Module.Free A (K.X (i + 1))] [Module.Finite A (K.X (i + 1))] : Ideal A :=
  HomologicalComplex.ScalarPresentation.fittingIdeal f K i (i + 1)

end CochainComplex.BerthelotOgus.Int
