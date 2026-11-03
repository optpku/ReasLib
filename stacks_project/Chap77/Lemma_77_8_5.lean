/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange.ZeroFunctor.Pure
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

variable {S : Scheme.{u}} {X B : AlgebraicSpace S} (f : X ⟶ B)

variable [FinitePresentation f] 

/- Lemma 77.8.5 (1): In Situation 77.7.1, if `f` is of finite presentation, and
`𝒢` is of finite presentation, flat over `B`, and pure relative to `B`, then
`F_zero` is an algebraic space. -/

section

/- Lemma 77.8.5 (2): In Situation 77.7.1, if `f` is of finite presentation, and
`𝒢` is of finite presentation, flat over `B`, and pure relative to `B`, then
`F_zero ⟶ B` is a closed immersion. -/

section

/- Lemma 77.8.5 (3): In Situation 77.7.1, if in addition `ℱ` is of finite type,
then `F_zero ⟶ B` is of finite presentation. -/

end

end
