/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.Descent
import StacksCheckRecall

/-!
# Lemma 99.7.6

In Situation 99.7.1, an fpqc covering `{X_i ⟶ X}` together with fpqc coverings
`{X_ijk ⟶ X_i ×_X X_j}` presents `Q_{F/X/B}(T)` as the equalizer of the Čech
parallel pair `∏_i Q_{F_i/X_i/B}(T) ⇉ ∏_{i,j,k} Q_{F_ijk/X_ijk/B}(T)` for every
scheme `T` over `B`. The same holds for `Q^{fp}_{F/X/B}`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite
open AlgebraicGeometry.AlgebraicSpace.Quot

noncomputable section

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace.Quot

/- Lemma 99.7.6 (1): fpqc descent for quotient points. -/

/- Lemma 99.7.6 (2): fpqc descent for finitely presented quotient points. -/

end AlgebraicGeometry.AlgebraicSpace.Quot
