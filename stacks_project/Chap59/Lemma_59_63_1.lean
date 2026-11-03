/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Sites.Etale.Cohomology.CharacteristicP
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

noncomputable section

universe u

/- Lemma 59.63.1 (1): for an affine scheme of characteristic `p`, the
constant `ZMod p` sheaf on the small etale site has zero cohomology in every
degree `q ≥ 2`. -/

/- Lemma 59.63.1 (2): for a quasi-compact and quasi-separated scheme of
dimension `d` and characteristic `p`, the constant `ZMod p` sheaf on the small
etale site has zero cohomology in every degree `q ≥ 2 + d`. -/

end
