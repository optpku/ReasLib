/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.ProjectiveSpectrum.Map.TensorProductBaseChange

@[expose] public section

open CategoryTheory
open scoped TensorProduct

noncomputable section

universe u

section

variable {R R' A : Type u} [CommRing R] [CommRing R'] [CommRing A]
variable [Algebra R R'] [Algebra R A]
variable (calA : Nat → Submodule R A) [GradedAlgebra calA]
variable (PcalA : AlgebraicGeometry.ProjTwistPresentation calA)
variable (PcalB : AlgebraicGeometry.ProjTwistPresentation
  (AlgebraicGeometry.tensorProductBaseChangeGrading calA :
    Nat → Submodule R' (R' ⊗[R] A)))
variable (n : Int)

/- Lemma 27.11.6: for the tensor-product base change `R' ⊗[R] A`, the natural `Proj` map
has full domain. -/

end
