/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Sites.Finite

/-!
# The small affine etale site

Mathlib already owns the canonical small affine etale site as `Scheme.AffineEtale`. Its
inclusion into the small etale site is `Scheme.AffineEtale.Spec`, and the induced topology is
`Scheme.AffineEtale.topology`.

This module equips that category with the finite part of its canonical induced
pretopology and identifies the resulting topology with the canonical one.
-/

@[expose] public section

open CategoryTheory

universe u v

namespace AlgebraicGeometry.Scheme

noncomputable section

/-- The pretopology of finite covering families on the small affine etale site
of `S`. -/
abbrev smallAffineEtalePretopology (S : Scheme.{u}) : Pretopology S.AffineEtale :=
  (AffineEtale.topology S).toPretopology ⊓ Pretopology.finite S.AffineEtale

/-- The precoverage of families on the small affine etale site that are both
covering for the canonical induced topology and finite. -/
abbrev smallAffineEtalePrecoverage (S : Scheme.{u}) : Precoverage S.AffineEtale :=
  (AffineEtale.topology S).toPrecoverage ⊓ Precoverage.finite S.AffineEtale

end

end AlgebraicGeometry.Scheme
