/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Seminormal

universe u

/- Lemma 29.47.5 (1): a seminormal ring is reduced. -/
@[stacks 0EUQ] #check (isReduced_of_seminormalRing :
  ∀ (A : Type u) [CommRing A] [SeminormalRing A], IsReduced A)

/- Lemma 29.47.5 (2): an absolutely weakly normal ring is reduced. -/
@[stacks 0EUQ] #check (isReduced_of_absolutelyWeaklyNormalRing :
  ∀ (A : Type u) [CommRing A] [AbsolutelyWeaklyNormalRing A], IsReduced A)

/- Lemma 29.47.5 (3): a seminormal scheme is reduced. -/

/- Lemma 29.47.5 (4): an absolutely weakly normal scheme is reduced. -/

