/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RelativeCycle.EffectiveLocality

/-!
# Lemma 62.8.3

Effectiveness of a relative `r`-cycle may be checked Zariski locally on the
source and target.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeCycle

/- Lemma 62.8.3: Let `f : X ⟶ S` be a morphism of schemes. Assume `S` locally
Noetherian and `f` locally of finite type. Let `r ≥ 0` be an integer. Let `α`
be a relative `r`-cycle on `X / S`. Then to check that `α` is effective we may
work Zariski locally on `X` and `S`. -/

end AlgebraicGeometry.RelativeCycle
