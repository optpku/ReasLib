/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject.Regularity.Noetherian
import StacksCheckRecall

@[expose] public section

open Opposite

noncomputable section

universe u

/- Lemma 31.20.8: for a quasi-coherent ideal subobject on a locally Noetherian scheme and a
point in its quotient support, the four stalk-generation conditions, the four affine
presentations, and the four neighborhood regularity conditions are equivalent. -/

/- The global consequence identifies all four regularity conditions for an ideal subobject on
a locally Noetherian scheme. -/

