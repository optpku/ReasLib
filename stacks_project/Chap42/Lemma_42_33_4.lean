/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.BivariantClass.ProperPushforward

open CategoryTheory CategoryTheory.Limits

universe u

/- Lemma 42.33.4: Proper pushforward sends a bivariant class `c` to the
bivariant class `properPushforward δ f g p c`, whose cap map is `c.cap` followed
by Chow pushforward along the base change of `f`. -/

