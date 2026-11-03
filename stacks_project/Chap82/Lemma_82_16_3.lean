/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.RationalEquivalence.ProperPushforward

/-!
# Proper pushforward of rational equivalence on algebraic spaces

In Situation 82.2.1, proper pushforward of cycles on good algebraic spaces
over `B` preserves rational equivalence.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Hom

/- Lemma 82.16.3: In Situation 82.2.1, let `X, Y / B` be good. Let
`p : X ⟶ Y` be a proper morphism. If `α ∼_rat β` as `k`-cycles on `X`, then
`properPushforwardHom α ∼_rat properPushforwardHom β` as `k`-cycles on `Y`. -/

end Hom

end AlgebraicGeometry.AlgebraicSpace
