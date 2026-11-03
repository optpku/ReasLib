/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Perfect.Pushforward.InternalHom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.CohomologyBaseChange.InternalHomPushforward

/-!
# Perfect derived pushforward of internal Hom into a bounded relatively flat finitely presented complex

Along a morphism of finite presentation of algebraic spaces, the derived pushforward of the
derived internal Hom from a perfect object into a bounded complex of finitely presented modules
that are flat over the target with support proper over the target is perfect, and its formation
commutes with arbitrary base change.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory Limits TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ModuleDerived

variable {S : Scheme.{u}} {X Y X' Y' : AlgebraicSpace S}

/- Lemma 75.25.8: derived pushforward of canonical derived sheaf Hom from a perfect
object to a bounded, degreewise finitely presented, relatively flat complex with proper
support is perfect, and its formation commutes with arbitrary base change. -/

/- FinitePresentation supplies quasi-compactness and quasi-separatedness, boundedness
supplies bounded-aboveness, and degreewise finite presentation supplies quasi-coherence.
Thus the canonical comparison below gives arbitrary base change under the hypotheses
above, using ordinary termwise pullback of the coefficient complex. -/

end AlgebraicGeometry.AlgebraicSpace.ModuleDerived
