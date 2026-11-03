/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.ClosedImmersion.Locality
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

/- Lemma 26.4.2: closed immersion of locally ringed spaces is local on the
target. -/

/- The earlier existential presentation is a thin view of the canonical inverse-image
restriction property. -/
#check LocallyRingedSpace.IsClosedImmersion.OnOpen

