/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.StandardZariskiCover.AffineOpen

/-!
# Standard-open refinements of affine-open covers

`StandardZariskiCover.OnAffineOpen` owns the finite distinguished-open cover of
one affine open. This file records the additional explicit data exhibiting
such a cover as a refinement of an ambient affine-open cover.
-/

@[expose] public section

open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u v w

namespace AlgebraicGeometry.Scheme.AffineOpenCover

/-- Explicit data exhibiting a finite standard-open cover of `V` as a refinement of `𝒰`. -/
@[stacks 01IX "standard-open refinement data"]
structure StandardRefinement {X : Scheme.{u}} (𝒰 : X.AffineOpenCover.{v})
    (V : X.affineOpens) where
  /-- The finite standard-open cover of `V`. -/
  cover : StandardZariskiCover.OnAffineOpen.{u, w} X V
  /-- The member of `𝒰` containing each member of the standard-open cover. -/
  toIndex : cover.index → 𝒰.I₀
  /-- A section on the chosen member of `𝒰` which defines each standard open. -/
  ambientSection : (i : cover.index) → Γ(X, (𝒰.f (toIndex i)).opensRange)
  /-- Each member of the standard-open cover is the basic open of its chosen ambient section. -/
  affineOpen_eq_basicOpen : ∀ i,
    (cover.affineOpen i : X.Opens) = X.basicOpen (ambientSection i)

namespace StandardRefinement

variable {X : Scheme.{u}} {𝒰 : X.AffineOpenCover.{v}} {V : X.affineOpens}

end StandardRefinement

end AlgebraicGeometry.Scheme.AffineOpenCover
