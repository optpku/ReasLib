/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Coordinate
public import ReasLib.AlgebraicGeometry.PuncturedAffineSpace.CoordinateCover
public import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projectivization of punctured affine space

This file owns the canonical projectivization map obtained by gluing the compatible ratio-coordinate
charts on the standard coordinate cover, together with a predicate recognizing that map from its
restrictions to that cover.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.PuncturedAffineSpace

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The universe-lifted coordinate index used by the relative affine-space model. -/
@[stacks 01KX "projectivization coordinate index"]
abbrev projectiveIndex (n : ℕ) : Type u := ULift.{u} (Fin (n + 1))

namespace Projectivization

/-- The homogeneous coordinate-ring map to global sections on punctured affine
`(n + 1)`-space. -/
@[stacks 01KX "homogeneous coordinates on punctured affine space"]
noncomputable abbrev coordinateMap :
    CommRingCat.of (coordinateRing (Fin (n + 1)) k) ⟶
      Scheme.Γ.obj (op (puncturedOpen (projectiveIndex n) k).toScheme) :=
  CommRingCat.ofHom
      ((MvPolynomial.renameEquiv k
        (Equiv.ulift : projectiveIndex n ≃ Fin (n + 1))).symm.toRingEquiv.toRingHom) ≫
    globalSectionsComparison (projectiveIndex n) k

end Projectivization

end AlgebraicGeometry.PuncturedAffineSpace
