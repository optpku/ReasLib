/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import ReasLib.AlgebraicGeometry.GluedCrossedAxes.Gluing
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Line.Gluing

/-!
# Projective-line components of glued crossed axes

The two axes glue through inversion to closed projective-line components.
Their images cover the glued scheme, and their scheme-theoretic intersection
consists of two distinct rational points, corresponding to zero and infinity.
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GluedCrossedAxes

/-- Comparison of a standard `ℙ¹` chart with the spectrum of its affine coordinate ring. -/
private def chartToAffineSpec (k : Type u) [Field k] (i : Fin 2) :
    (ProjectiveLine.standardOpens k i).toScheme ⟶
      Spec (.of (MvPolynomial (ULift.{u} (Fin 1)) k)) :=
  (ProjectiveSpace.CoordinateChart.iso (R := k) 1 i).hom ≫
    (AffineSpace.SpecIso (ULift.{u} (Fin 1)) (CommRingCat.of k)).hom

end AlgebraicGeometry.GluedCrossedAxes
