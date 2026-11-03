/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RelativeCycle.Descent

/-!
# Descent of relative cycles along flat pullbacks

A family of `r`-cycles on fibres of `X / S` is a relative cycle if and only if
each flat pullback along a jointly surjective family of flat, locally finite
type morphisms of relative dimension `e` is a relative cycle.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Hom

universe u v

namespace AlgebraicGeometry.RelativeCycle

/- Lemma 62.6.4: Let `f : X ⟶ S` be a morphism of schemes. Assume `S` locally
Noetherian and `f` locally of finite type. Let `r, e ≥ 0` be integers. Let `α`
be a family of `r`-cycles on fibres of `X / S`. Let `{f_i : X_i ⟶ X}` be a
jointly surjective family of flat morphisms, locally of finite type, and of
relative dimension `e`. Then `α` is a relative `r`-cycle if and only if each
flat pullback `flatPullback (family i).hom e α` is a relative cycle. -/

/- If every flat pullback of a family of `r`-cycles along a jointly surjective
family of flat, locally finite type morphisms of relative dimension `e` is a relative cycle, then
the original family is a relative cycle. -/

end AlgebraicGeometry.RelativeCycle
