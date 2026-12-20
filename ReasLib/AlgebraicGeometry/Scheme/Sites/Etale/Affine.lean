/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.AffineOver.Pretopology
public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Basic
public import Mathlib.CategoryTheory.Sites.Finite

/-!
# The big affine etale site

This module defines the finite etale pretopology on affine schemes over a fixed
scheme and identifies its generated topology with the canonical topology
induced from the big etale slice site.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Scheme

/-- The pretopology of finite etale covering families on affine schemes over
`S`. -/
noncomputable abbrev bigAffineEtalePretopology (S : Scheme.{u}) : Pretopology S.AffineOver :=
  let comapPretopology (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
      [P.IsMultiplicative] (F : S.AffineOver ⥤ Scheme.{u})
      [Limits.PreservesLimitsOfShape Limits.WalkingCospan F] : Pretopology S.AffineOver :=
    ((Scheme.precoverage P).comap F).toPretopology
  comapPretopology @Etale (AffineOver.toScheme S) ⊓ Pretopology.finite S.AffineOver

/-- The precoverage of families on affine schemes over `S` that are both
etale-covering after forgetting to schemes and finite. -/
noncomputable abbrev bigAffineEtalePrecoverage (S : Scheme.{u}) : Precoverage S.AffineOver :=
  Scheme.etalePrecoverage.comap (AffineOver.toScheme S) ⊓
    Precoverage.finite S.AffineOver

/-- The canonical etale Grothendieck topology on affine schemes over `S`,
induced from the big etale topology on the slice over `S`. -/
noncomputable abbrev bigAffineEtaleTopology (S : Scheme.{u}) : GrothendieckTopology S.AffineOver :=
  affineOverTopology S (S.overGrothendieckTopology @Etale)

end AlgebraicGeometry.Scheme
