/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RelativeCycle.HCovering

/-!
# Descent of relative cycles along h coverings

A family of `r`-cycles on fibres of `X / S` is a relative cycle if and only if
every base change along an h covering of `S` is a relative cycle.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u v

namespace AlgebraicGeometry.RelativeCycle

/- Lemma 62.6.3: if `S` is locally Noetherian and `f : X ⟶ S` is locally of
finite type, then a family `α` of `r`-cycles on fibres of `X / S` is a
relative `r`-cycle if and only if every base change of `α` along an h
covering `{g_i : S_i ⟶ S}` is a relative `r`-cycle. -/

end AlgebraicGeometry.RelativeCycle
