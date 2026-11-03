/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.FppfEtale.Cohomology
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped Bicategory

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

open FppfEtale

/- Lemma 96.23.2 (1): the module presheaf is an fppf sheaf. -/

/- Lemma 96.23.2 (2): derived restriction is ordinary restriction in degree zero. -/

/- Lemma 96.23.2 (3): global cohomology agrees in every nonnegative degree. -/

/- Lemma 96.23.2 (4): objectwise cohomology agrees in every nonnegative degree. -/

/- Lemma 96.23.2 (5): derived global sections agree. -/

/- Lemma 96.23.2 (6): derived objectwise sections agree. -/

/- Lemma 96.23.2 (7): higher direct images agree after fppf sheafification. -/

/- Lemma 96.23.2 (8): derived inverse images agree after derived topology change. -/

end AlgebraicGeometry.GroupoidsOver

