/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.EnoughPoints
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry Scheme

universe u

/- Lemma 59.30.1 (1): the small affine Zariski site has enough points. -/

/- Lemma 59.30.1 (2): the small Zariski site has enough points. -/

/- Lemma 59.30.1 (3): the small affine étale site has enough points. -/

/- Lemma 59.30.1 (4): the small étale site has enough points. -/
@[stacks 06VX] #check
  (AlgebraicGeometry.Scheme.hasEnoughPoints_smallEtale :
    ∀ (S : Scheme.{u}),
      GrothendieckTopology.HasEnoughPoints.{u} (smallEtaleTopology S))

/- Lemma 59.30.1 (5): the big Zariski site over `S` has enough points. -/

/- Lemma 59.30.1 (6): the affine-over Zariski site over `S` has enough points. -/

/- Lemma 59.30.1 (7): the big étale site over `S` has enough points. -/

/- Lemma 59.30.1 (8): the affine-over étale site over `S` has enough points. -/

/- Lemma 59.30.1 (9): the big smooth site over `S` has enough points. -/

/- Lemma 59.30.1 (10): the affine-over smooth site over `S` has enough points. -/

/- Lemma 59.30.1 (11): the big syntomic site over `S` has enough points. -/

/- Lemma 59.30.1 (12): the affine-over syntomic site over `S` has enough points. -/

/- Lemma 59.30.1 (13): the big fppf site over `S` has enough points. -/

/- Lemma 59.30.1 (14): the affine-over fppf site over `S` has enough points. -/

