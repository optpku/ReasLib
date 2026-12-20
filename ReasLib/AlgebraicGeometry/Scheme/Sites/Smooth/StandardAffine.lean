/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily.AffineOver
public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardSmooth
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Smooth.Affine

/-!
# Standard affine presentations of the smooth site

Finite standard smooth charts generate a source-independent pretopology on
the affine slice.  This is kept separate from the canonical restricted smooth
topology; the comparison supplied here is an inclusion of covering presieves.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Smooth.StandardAffine

/-- A finite standard smooth covering of the affine source scheme of `U`. -/
abbrev covering {S : Scheme.{u}} (U : S.AffineOver) :=
  StandardSmoothCovering U.obj.left

/-- A presieve on an affine `S`-scheme is standard-smooth-covering when it is
represented by a finite standard smooth covering of its source scheme. -/
def presieve {S : Scheme.{u}} {U : S.AffineOver}
    (R : Presieve U) : Prop :=
  ∃ 𝒰 : covering U,
    R = AffineOver.ofAffineFamilyPresieve U 𝒰.toAffineFamily

end AlgebraicGeometry.Scheme.Smooth.StandardAffine
