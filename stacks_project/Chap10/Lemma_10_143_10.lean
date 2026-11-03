/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Extension.Presentation.Core
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import ReasLib.RingTheory.Etale.QuotientLift
import StacksCheckRecall

/-!
Lemma 10.143.10 (04D1): etale algebras over a quotient lift to the base ring.

The two coefficient lemmas and the quotient comparison equivalence are small source-facing
bridges.  The Jacobian construction belongs to the proof route and is deliberately not part of
the chapter API.

@stack 04D1
-/

@[expose] public section

universe u v

namespace Algebra

section

variable {R : Type u} {Sbar : Type v} [CommRing R] (I : Ideal R)
variable [CommRing Sbar] [Algebra (R ⧸ I) Sbar] [Etale (R ⧸ I) Sbar]

/-- The lifted presentation model reduces to the given quotient algebra. -/
noncomputable def reduced_presentation_quotient_equiv {ι : Type*} {σ : Type*}
    [Algebra R Sbar] [IsScalarTower R (R ⧸ I) Sbar]
    (P : Algebra.Presentation (R ⧸ I) Sbar ι σ) [P.HasCoeffs R] :
    (P.ModelOfHasCoeffs R ⧸ Ideal.map (algebraMap R (P.ModelOfHasCoeffs R)) I) ≃ₐ[R ⧸ I] Sbar :=
  (Algebra.TensorProduct.quotIdealMapEquivQuotTensor (P.ModelOfHasCoeffs R) I).trans
    (P.tensorModelOfHasCoeffsEquiv R)

#check @Algebra.Etale
#check @Algebra.Presentation.HasCoeffs
#check @Algebra.TensorProduct.quotIdealMapEquivQuotTensor

end

end Algebra
