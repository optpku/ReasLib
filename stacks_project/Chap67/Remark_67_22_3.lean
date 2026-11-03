/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.EtaleLocal
import StacksCheckRecall

/-!
# Composition of étale-local morphisms of algebraic spaces

If a scheme-morphism property that is étale local on source-and-target is stable
under composition, then so is its lift to morphisms of algebraic spaces.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Remark 67.22.3: If a property `P` of morphisms of schemes is étale local on
source-and-target and stable under composition, then the class of morphisms of
algebraic spaces having property `P` is stable under composition. -/

/- The composition of morphisms of algebraic spaces having the lift of an
étale-local-on-source-and-target property `P` has that lift, when `P` is stable
under composition. -/

end AlgebraicGeometry.AlgebraicSpace
