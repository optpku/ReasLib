/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.ObstructionTheory
public import ReasLib.RingTheory.Extension.Cotangent.Obstruction.Derived

/-! # Obstruction theory of an affine polynomial quotient -/

@[expose] public section

set_option backward.privateInPublic true

open CategoryTheory AlgebraicGeometry GroupoidsOver
noncomputable section
universe u

namespace AlgebraicGeometry.Deformation.PresentedAlgebra

variable {Λ ι : Type u} [CommRing Λ] [IsNoetherianRing Λ]
variable (J : Ideal (MvPolynomial ι Λ))

end AlgebraicGeometry.Deformation.PresentedAlgebra
