/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Completion

@[expose] public section

open AlgebraicGeometry IsLocalRing
open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedSpectrum

/- The affine-spectrum morphism induced by completion at the maximal ideal. -/
#check (AlgebraicGeometry.PuncturedSpectrum.completionSpecMap :
    ∀ (A : Type u) [CommRing A] [IsLocalRing A],
      Spec (CommRingCat.of (AdicCompletion (maximalIdeal A) A)) ⟶
        Spec (CommRingCat.of A))

/- The affine completion morphism pulls the punctured open back to the punctured open. -/

/- The morphism between punctured spectra induced by completion at the maximal ideal. -/

/- The punctured-spectrum completion morphism agrees with the affine completion morphism
after both open immersions. -/

end AlgebraicGeometry.PuncturedSpectrum
