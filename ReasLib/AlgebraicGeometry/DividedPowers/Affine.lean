/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import ReasLib.RingTheory.DividedPowers.Localization

@[expose] public section

open AlgebraicGeometry

namespace DividedPowers

universe u

variable {R : Type u} [CommRing R] {I : Ideal R} (γ : DividedPowers I)

/-- The quasi-coherent ideal on the affine spectrum associated to `I`. -/
noncomputable def affineIdeal : (Spec (.of R)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (I.comap (Scheme.ΓSpecIso (.of R)).hom.hom)

end DividedPowers
