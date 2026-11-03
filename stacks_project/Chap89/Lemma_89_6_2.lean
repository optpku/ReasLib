/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Regular.Completion
import StacksCheckRecall

/-!
# Lemma 89.6.2

Regularity of henselian local rings, and global regularity, after base change
to the maximal-ideal completion of a Noetherian local ring.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing

universe u

namespace AlgebraicGeometry.AlgebraicSpace



/- Lemma 89.6.2 (1): For a Noetherian local ring `A` and a decent algebraic space `X`
locally of finite type over `Spec(A)`, with `Y = completionBaseChange A X`, regularity of
`henselianLocalRing Y y` implies regularity of `henselianLocalRing X x` at the image
point `x`. -/

/- Lemma 89.6.2 (2): In the same setting, if `y` lies in the closed fibre, then
`henselianLocalRing Y y` is regular if and only if `henselianLocalRing X x` is
regular. -/

/- Lemma 89.6.2 (3): If in addition `X` is proper over `A`, then `X` is regular if and
only if `Y = completionBaseChange A X` is regular. -/

end AlgebraicGeometry.AlgebraicSpace
