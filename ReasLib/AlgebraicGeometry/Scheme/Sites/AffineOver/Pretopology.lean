/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AffineOver
public import Mathlib.CategoryTheory.Sites.Pretopology

/-!
# Pretopologies on affine scheme slices

This module upgrades the restriction of an arbitrary Grothendieck topology on
`Over S` to a pretopology on its affine full subcategory.  The required
isomorphism, composition, and pullback stability are inherited by
`Precoverage.comap` from the ambient topology.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- The pretopology on affine schemes over `S` obtained by restricting a
Grothendieck topology on `Over S`. -/
noncomputable abbrev affineOverPretopology (S : Scheme.{u}) (J : GrothendieckTopology (Over S)) :
    Pretopology S.AffineOver :=
  (affineOverPrecoverage S J).toPretopology

end AlgebraicGeometry.Scheme
