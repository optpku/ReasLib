/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.ClosedImmersion
import StacksCheckRecall

/-!
# Lemma 18.25.1

The generic kernel-annihilation predicate and all closed-immersion consequences are owned in
ReasLib.  The source's two hypotheses remain separate, matching its deliberate choice not to
define a bundled notion of closed immersion for ringed topoi.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.MorphismOfTopoiIn
open RingedSite.Hom.ModulePushforward

noncomputable section

universe uX vX uY vY w z

namespace RingedSite.Hom.ModulePushforward

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vX, z}]

/- Lemma 18.25.1 (1) (08M3): under the closed-immersion and epic structure-map hypotheses,
module pushforward is exact. -/

/- Lemma 18.25.1 (2) (08M3): under the same hypotheses, module pushforward is fully
faithful. -/

/- Lemma 18.25.1 (3) (08M3): the essential image consists exactly of module sheaves
annihilated by the kernel of the structure-sheaf map. -/

end RingedSite.Hom.ModulePushforward
