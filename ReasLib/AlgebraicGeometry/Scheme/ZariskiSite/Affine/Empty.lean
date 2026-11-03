/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.ZariskiSite.Affine.Cover.Small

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
