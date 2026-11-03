/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.BaseChange.ClosedVanishing
import StacksCheckRecall

/-!
# Making a map of quasi-coherent modules vanish on a closed subscheme

Over an affine base, vanishing of a quasi-coherent map after quasi-compact base change
is witnessed by a closed subscheme of the base.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules

/- Lemma 77.8.2 (1): Vanishing after quasi-compact base change is witnessed by a
closed subscheme through which the base change factors. -/

/- Lemma 77.8.2 (2): Finite type and quasi-compact scheme-theoretic support allow
the closed subscheme to be taken of finite presentation. -/

end AlgebraicGeometry.AlgebraicSpace.Modules
