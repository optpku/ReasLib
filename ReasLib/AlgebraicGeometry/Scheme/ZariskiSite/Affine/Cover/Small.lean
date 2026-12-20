/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.CategoryTheory.Sites.Pretopology
public import ReasLib.AlgebraicGeometry.Scheme.StandardZariskiCover.AffineFamily
public import ReasLib.AlgebraicGeometry.Scheme.StandardZariskiCover.AffineOpen
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Affine.Basic.Big
public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Affine.Basic.Small

/-!
# Standard covers on the small affine Zariski site

This leaf turns finite distinguished-open covers inside an affine open into a
pretopology on the small affine Zariski carrier with arbitrary inclusions.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.ObjectProperty
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

variable (S : Scheme.{u})

/-- A standard Zariski cover of an affine open, viewed in the small affine
Zariski site. The underlying cover data is `StandardZariskiCover.OnAffineOpen`. -/
@[stacks 020T "small affine standard cover"]
abbrev SmallAffineZariskiStandardCover (U : S.smallAffineZariskiSite) :=
  StandardZariskiCover.OnAffineOpen.{u, u} S ⟨U.obj, U.property⟩

namespace SmallAffineZariskiStandardCover

/-- The `i`-th distinguished-open member of a small affine Zariski standard
cover, viewed as an affine open of `S`. -/
def siteObj {U : S.smallAffineZariskiSite}
    (𝒰 : SmallAffineZariskiStandardCover S U) (i : 𝒰.index) : S.smallAffineZariskiSite where
  obj := (StandardZariskiCover.OnAffineOpen.affineOpen 𝒰 i).1
  property := (StandardZariskiCover.OnAffineOpen.affineOpen 𝒰 i).2

end SmallAffineZariskiStandardCover

end AlgebraicGeometry.Scheme
