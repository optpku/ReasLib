/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall

public import ReasLib.AlgebraicGeometry.RelativeCycle.Equidimensional.FppfDescent

/-!
# Fppf descent of equidimensional relative cycles

Equidimensionality of a relative `r`-cycle on `X / S` may be checked after
base change along an fppf covering of `S`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Hom.CyclesOnFibers
open scoped AlgebraicGeometry

noncomputable section

universe u v

namespace AlgebraicGeometry.RelativeCycle

/- Lemma 62.7.5: Let `f : X ⟶ S` be a morphism of schemes. Assume `S` locally
Noetherian and `f` locally of finite type. Let `r ≥ 0` be an integer. Let `α`
be a relative `r`-cycle on `X / S`. Let `{g i : Si i ⟶ S}` be an fppf covering.
Then `α` is equidimensional if and only if each base change
`baseChange f (g i) r α` is equidimensional. -/

/- Equidimensionality of a relative `r`-cycle may be checked after base change
along an indexed fppf covering family `{g i : Si i ⟶ S}`. -/

end AlgebraicGeometry.RelativeCycle
