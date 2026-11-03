/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Distance.Properties

open Set TopologicalSpace
open scoped AlgebraicGeometry

universe u

open AlgebraicGeometry AlgebraicGeometry.Scheme

/- Lemma 52.18.1 (1): the distance from a point `y` to a closed subset `Z` of a
Noetherian scheme is zero exactly when `y ∈ Z`. -/

/- Lemma 52.18.1 (2): every sublevel set of the distance to `Z` is stable under
specialization. -/

/- Lemma 52.18.1 (3): at a point `z` of the reduced closure of `y` whose image lies in
`Z`, the dimension of the local ring of that closure is at least the distance from `y` to
`Z`. -/

/- Lemma 52.18.1 (4): if `δ` is a dimension function and `δmax` is its maximum on `Z`,
then the distance to `Z` is bounded below by `δ y - δmax`. -/

/- Lemma 52.18.1 (5): for the spectrum of a catenary Noetherian local ring, distance to
the closed point equals the dimension of the closure of the given point. -/

/- Lemma 52.18.1 (6): restriction to an open subscheme can only increase the distance to
the restricted closed subset. -/

/- Lemma 52.18.1 (7): on a catenary Noetherian scheme, the distance of an immediate
generalization of `y` to `Z` is at most the distance of `y` to `Z` plus one. -/

/- Lemma 52.18.1 (8): in a catenary Noetherian scheme, a zigzag with `k` immediate
left specializations, starting at a point of `Z`, ends at distance at most `k` from `Z`. -/

