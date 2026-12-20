/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Cover.AffineFamily.AffineOver
public import ReasLib.AlgebraicGeometry.Scheme.Cover.StandardSyntomic
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Syntomic.Affine

/-!
# Standard affine presentations of the syntomic site

Finite standard syntomic charts generate a source-independent pretopology on
the affine slice.  It remains distinct from the canonical restricted syntomic
topology until a refinement theorem proves equality.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Syntomic.StandardAffine

/-- A finite standard syntomic covering of the affine source scheme of `U`. -/
abbrev covering {S : Scheme.{u}} (U : S.AffineOver) :=
  StandardSyntomicCovering (AffineOver.obj U).left

/-- A presieve on an affine `S`-scheme is standard-syntomic-covering when it
is represented by a finite standard syntomic covering of its source scheme. -/
def presieve {S : Scheme.{u}} {U : S.AffineOver}
    (R : Presieve U) : Prop :=
  ∃ 𝒰 : covering U,
    R = AffineOver.ofAffineFamilyPresieve U 𝒰.toAffineFamily

end AlgebraicGeometry.Scheme.Syntomic.StandardAffine
