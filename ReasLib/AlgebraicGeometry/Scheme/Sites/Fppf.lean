/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AffineOver.Pretopology
public import Mathlib.CategoryTheory.Sites.Finite
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fppf.Refinement
public import ReasLib.AlgebraicGeometry.Scheme.Cover.Fppf.Stability

/-!
# The big affine fppf site

This module defines the finite fppf pretopology on affine schemes over a fixed
scheme and identifies its generated topology with the canonical topology
induced from the big fppf slice site.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Scheme

/-- The precoverage of families on affine schemes over `S` that are both
fppf-covering after forgetting to schemes and finite. -/
noncomputable abbrev bigAffineFppfPrecoverage (S : Scheme.{u}) : Precoverage S.AffineOver :=
  Scheme.fppfPrecoverage.comap (AffineOver.toScheme S) ⊓
    Precoverage.finite S.AffineOver

/-- The canonical fppf Grothendieck topology on affine schemes over `S`,
induced from the big fppf topology on the slice over `S`. -/
noncomputable abbrev bigAffineFppfTopology (S : Scheme.{u}) : GrothendieckTopology S.AffineOver :=
  affineOverTopology S (Scheme.fppfTopology.over S)

end AlgebraicGeometry.Scheme
