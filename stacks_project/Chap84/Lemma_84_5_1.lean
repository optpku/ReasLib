/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SmallToBig.Sections
import StacksCheckRecall

/-!
# Lemma 84.5.1

For a sheaf of sets `F` on the small étale site of an algebraic space `X`,
inverse image along `π_X` is identified objectwise with global sections of
small-site pullback, and the same presheaf is a sheaf for smooth, syntomic,
fppf, fpqc, and ph coverings.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Etale.SmallToBig
open scoped MorphismOfTopoiIn

universe u

/- Lemma 84.5.1 (1): inverse image along `π_X` is given by
`(π_X⁻¹ F)(Y) = Γ(Y_étale, f_small⁻¹ F)` for `f : Y ⟶ X` in `(Spaces/X)_étale`. -/

/- Lemma 84.5.1 (2): `π_X⁻¹ F` satisfies the sheaf condition for smooth coverings. -/

/- Lemma 84.5.1 (3): `π_X⁻¹ F` satisfies the sheaf condition for syntomic coverings. -/

/- Lemma 84.5.1 (4): `π_X⁻¹ F` satisfies the sheaf condition for fppf coverings. -/

/- Lemma 84.5.1 (5): `π_X⁻¹ F` satisfies the sheaf condition for fpqc coverings. -/

/- Lemma 84.5.1 (6): `π_X⁻¹ F` satisfies the sheaf condition for ph coverings. -/

end
