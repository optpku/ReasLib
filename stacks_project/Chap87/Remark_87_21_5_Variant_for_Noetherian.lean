/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.ChosenFppf.NoetherianLocalMorphismProperty
import StacksCheckRecall

/-!
# Local tests of morphism properties of locally Noetherian formal algebraic spaces

A local property of morphisms of Noetherian adic rings yields three equivalent
étale affine tests for locally Noetherian formal algebraic spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.ChosenBigFppfSite TopologicalRing

universe u v

namespace AlgebraicGeometry.IsFormalAlgebraicSpace.IsLocallyNoetherian

/- Remark 87.21.5 (Variant for Noetherian): the universal affine étale test,
the target-cover test, and the source-cover test are equivalent for a local
property of morphisms of Noetherian adic rings. -/

end AlgebraicGeometry.IsFormalAlgebraicSpace.IsLocallyNoetherian
