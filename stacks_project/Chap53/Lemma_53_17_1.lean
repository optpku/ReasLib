/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.Scheme.Module.Picard.Relative.Torsion

@[expose] public section

universe u

namespace AlgebraicGeometry.Curve

/- Lemma 53.17.1 (1): if `n ≥ 1` is invertible in an algebraically closed field `k`,
the `n`-torsion in the Picard group of a smooth projective curve `X` is additively
equivalent to `2 * genus X` copies of `ZMod n`. -/

/- Lemma 53.17.1 (2): in characteristic `p`, the `p ^ m`-torsion in the Picard group
of a smooth projective curve `X` has one fixed rank `f ≤ genus X` for every `m ≥ 1`. -/

end AlgebraicGeometry.Curve
