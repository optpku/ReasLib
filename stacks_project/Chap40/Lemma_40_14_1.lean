/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.GroupoidScheme.Finite

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace AlgebraicGeometry.Scheme.Groupoid

end AlgebraicGeometry.Scheme.Groupoid

/- Lemma 40.14.1: a groupoid scheme with finite source and target maps admits an invariant
closed filtration beginning with the whole object scheme, with empty total intersection, and
with source pullback finite locally free of rank `r + 1` on the difference of stages `r`
and `r + 1`. -/

