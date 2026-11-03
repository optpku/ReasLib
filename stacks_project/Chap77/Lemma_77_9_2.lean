/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.IsomorphismLocus.ProperSupport
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

variable {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)

variable [LocallyOfFinitePresentation f] 

/- Lemma 77.9.2: In Situation 77.7.1, if `f` is locally of finite presentation,
`ℱ` is locally of finite presentation and flat over `B`, its support is proper over
`B`, and `u` is surjective, then the isomorphism functor is an algebraic space. -/

section

/- Under the same hypotheses, the canonical structural morphism is a closed immersion. -/

/- If `𝒢` is of finite presentation, the structural morphism is of finite presentation. -/

end
