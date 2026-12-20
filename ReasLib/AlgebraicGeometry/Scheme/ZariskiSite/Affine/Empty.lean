/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Affine.Cover.Small

/-!
# The empty affine open in the small Zariski site

For a scheme `X`, the empty open is affine, since it is the spectrum of the zero
ring. `AffineZariski.empty X` packages the bottom open and its affineness as the
canonical empty object of the small affine Zariski site of `X`.
-/

@[expose] public section

open AlgebraicGeometry
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.AffineZariski

/-- The canonical empty affine open in the small affine Zariski site. -/
def empty (X : Scheme.{u}) : X.smallAffineZariskiSite where
  obj := ⊥
  property := isAffineOpen_bot X

end AlgebraicGeometry.Scheme.AffineZariski

end
