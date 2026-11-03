/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Intersection.Number

/-!
# Additivity of intersection numbers on algebraic spaces

Intersection numbers of invertible modules with a closed subspace proper over a
field are additive in each invertible factor.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.Intersection

section

-- Local instance justification (defeq pin): the imported intersection-number API elaborates HasInjectiveResolutions using Abelian-induced Preadditive and HasZeroMorphisms structures; this alignment makes the resolution binders and all three number applications use those same structures.
attribute [local instance 2000] Abelian.toPreadditive Preadditive.preadditiveHasZeroMorphisms

end

end AlgebraicGeometry.AlgebraicSpace.Modules.Intersection
