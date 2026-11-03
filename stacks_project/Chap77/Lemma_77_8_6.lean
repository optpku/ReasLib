/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange.ZeroFunctor.ProperSupport
import StacksCheckRecall

/-!
# Vanishing functor under proper support

In Situation 77.7.1, if `f` is locally of finite presentation, `𝒢` is of finite
presentation and flat over `B`, and the support of `𝒢` is proper over `B`, then
`F_zero` is an algebraic space and `F_zero ⟶ B` is a closed immersion. If `ℱ` is
of finite type, that morphism is of finite presentation.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

variable {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)

variable [LocallyOfFinitePresentation f] 

/- Lemma 77.8.6 (1): In Situation 77.7.1, if `f` is locally of finite presentation,
`𝒢` is of finite presentation and flat over `B`, and the support of `𝒢` is proper
over `B`, then the functor `F_zero` is an algebraic space. -/

section

/- Lemma 77.8.6 (2): In Situation 77.7.1, if `f` is locally of finite presentation,
`𝒢` is of finite presentation and flat over `B`, and the support of `𝒢` is proper
over `B`, then `F_zero ⟶ B` is a closed immersion. -/

section

/- Lemma 77.8.6 (3): In Situation 77.7.1, if in addition `ℱ` is of finite type, then
`F_zero ⟶ B` is of finite presentation. -/

end

end

end AlgebraicGeometry.AlgebraicSpace.Modules
