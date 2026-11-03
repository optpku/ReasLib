/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.EtaleCover
public import Mathlib.CategoryTheory.CommSq
public import Mathlib.Data.List.TFAE

/-!
# Local representability by algebraic spaces

Representability of a morphism between formal algebraic spaces can be tested
on surjective étale squares or affine étale covering families.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.GrothendieckTopology
open AlgebraicGeometry AlgebraicGeometry.ChosenBigFppfSite

universe u v

namespace AlgebraicGeometry.ChosenBigFppfSite

namespace representableByAlgebraicSpaces

namespace existsSurjectiveEtaleSquare

end existsSurjectiveEtaleSquare

namespace forallVerticalRepresentable

end forallVerticalRepresentable

namespace existsCoverOnTarget

end existsCoverOnTarget

namespace existsCoverOnSource

end existsCoverOnSource

end representableByAlgebraicSpaces

end AlgebraicGeometry.ChosenBigFppfSite
