/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChosenFppf.QuasiCompact

/-!
# Quasi-compact fibre products of schemes over a sheaf

Fibre products of morphisms from quasi-compact or affine objects of a chosen
big fppf site into a sheaf may be tested for quasi-compactness in the sheaf
category.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry.ChosenBigFppfSite

noncomputable section

universe u v

namespace AlgebraicGeometry.ChosenBigFppfSite

namespace forallQuasiCompactPullback

end forallQuasiCompactPullback

namespace forallAffineQuasiCompactPullback

end forallAffineQuasiCompactPullback

end AlgebraicGeometry.ChosenBigFppfSite
