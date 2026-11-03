/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RelativeCycle.Functoriality
public import ReasLib.AlgebraicGeometry.RelativeCycle.BaseChange
public import stacks_project.Chap62.Lemma_62_6_6_Family

/-!
# Functoriality of relative cycles

Restriction, base change, flat pullback, and proper pushforward preserve
the relative-cycle condition on families of fibrewise `r`-cycles.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.RelativeCycle

/- Lemma 62.6.2 (1): if `α` is a relative `r`-cycle on `X / S`, then any
restriction of `α` to a morphism of opens `φ : U ⟶ V` over `f` is a relative
`r`-cycle. -/

/- Lemma 62.6.2 (2): if `α` is a relative `r`-cycle on `X / S`, then any base
change `g^*α` of `α` along `g : S' ⟶ S` is a relative `r`-cycle. -/

/- Lemma 62.6.2 (3): if `α` is a relative `r`-cycle on `X / S`, then any flat
pullback `p^*α` of `α` along a flat morphism of relative dimension `e` is a
relative `(r + e)`-cycle. -/

/- Lemma 62.6.2 (4): if `α` is a relative `r`-cycle on `X / S`, then any proper
pushforward `h_*α` of `α` along a proper morphism over `S` is a relative
`r`-cycle. -/

end AlgebraicGeometry.RelativeCycle
