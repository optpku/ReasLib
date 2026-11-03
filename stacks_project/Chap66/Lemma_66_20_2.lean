/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SectionVanishing
import StacksCheckRecall

/-!
# Largest vanishing open of a local section on `X_spaces,étale`

The vanishing locus is realized by an open subspace. The restriction and geometric-germ
characterizations describe the largest such open and all three conclusions of the lemma.
-/

open CategoryTheory AlgebraicGeometry Opposite

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Lemma 66.20.2 (1): the vanishing locus is the largest open on which the section is zero. -/

/- The vanishing locus is the point set of an actual open subspace. -/

/- Conclusion (2): restriction along every site arrow vanishes precisely over this open. -/

/- Conclusion (3): the germ at the composed geometric point vanishes precisely on this open. -/

end AlgebraicGeometry.AlgebraicSpace
