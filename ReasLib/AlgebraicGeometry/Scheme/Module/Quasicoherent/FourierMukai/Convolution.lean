/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.FourierMukai.UniversalVanishing
public import ReasLib.AlgebraicGeometry.Scheme.Module.Quasicoherent.ExactAdmissible

/-!
# The middle projection of a triple fiber product

For three schemes over an affine base, `pr12_comp_snd` identifies the
projection to the middle scheme with the composite through the fiber
product of the first two schemes. The equality records the projection
convention used in kernel convolution on triple fiber products.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.QCoh

variable {R : Type u} [CommRing R]
variable {X Y Z : Scheme.{u}}
variable (x : X ⟶ Spec (CommRingCat.of R))
variable (y : Y ⟶ Spec (CommRingCat.of R))
variable (z : Z ⟶ Spec (CommRingCat.of R))

/-- The projection from the triple fiber product to its middle factor factors
through the projection to the first two factors. -/
theorem pr12_comp_snd :
    pr12 y z x ≫ Limits.pullback.snd x y =
      Limits.pullback.fst (Limits.pullback.snd x y ≫ y) z ≫
        Limits.pullback.snd x y := rfl

end AlgebraicGeometry.Scheme.QCoh
