/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import ReasLib.RingTheory.DividedPowers.Localization

/-!
# Ideals with divided powers on affine spectra

For an ideal `I` in a commutative ring `R`, `DividedPowers.affineIdeal`
constructs the corresponding quasi-coherent ideal sheaf on `Spec R` by
transporting `I` along the isomorphism from the global sections of
`Spec R` to `R`.
-/

@[expose] public section

open AlgebraicGeometry

namespace DividedPowers

universe u

variable {R : Type u} [CommRing R] {I : Ideal R} (γ : DividedPowers I)

/-- The quasi-coherent ideal on the affine spectrum associated to `I`. -/
noncomputable def affineIdeal : (Spec (.of R)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (I.comap (Scheme.ΓSpecIso (.of R)).hom.hom)

end DividedPowers
