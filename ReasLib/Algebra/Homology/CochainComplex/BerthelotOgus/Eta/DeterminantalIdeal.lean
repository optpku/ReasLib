/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import ReasLib.Algebra.Homology.CochainComplex.BerthelotOgus.Eta.Int.DeterminantalIdeal

/-!
# Determinantal ideals for nonnegative Berthelot-Ogus eta presentations

The nonnegative construction is defined directly on an `ℕ`-indexed cochain complex.  Extension by
zero to integer degrees is exposed only through canonical comparison API, so the public datum does
not depend on private instances or a chosen bridge representation.
@stack 0GSU
-/

@[expose] public section

open CategoryTheory ComplexShape

noncomputable section

universe u v w

namespace CochainComplex.BerthelotOgus.Nat

variable {A : Type u} [CommRing A]

/-- The map `(f, d i (i + 1))` defining the degree-`i` eta presentation of a nonnegative
complex. -/
@[stacks 0F7V "nonnegative Berthelot-Ogus eta presentation map"]
abbrev etaPresentationMap
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℕ) (i : ℕ) :
    K.X i →ₗ[A] K.X i × K.X (i + 1) :=
  HomologicalComplex.ScalarPresentation.map f K i (i + 1)

/-- The nonnegative eta presentation quotient in degree `i`. -/
@[stacks 0F7V "nonnegative Berthelot-Ogus eta presentation quotient"]
abbrev etaPresentationQuotient
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℕ) (i : ℕ) :=
  HomologicalComplex.ScalarPresentation.quotient f K i (i + 1)

/-- The degree-`i` Berthelot-Ogus determinantal ideal of a nonnegative cochain complex. -/
@[stacks 0F7V "nonnegative Berthelot-Ogus eta determinantal ideal"]
def etaDeterminantalIdeal
    (f : A) (K : CochainComplex (ModuleCat.{v} A) ℕ) (i : ℕ)
    [Module.Finite A (K.X i)]
    [Module.Free A (K.X (i + 1))] [Module.Finite A (K.X (i + 1))] : Ideal A :=
  HomologicalComplex.ScalarPresentation.fittingIdeal f K i (i + 1)

end CochainComplex.BerthelotOgus.Nat
