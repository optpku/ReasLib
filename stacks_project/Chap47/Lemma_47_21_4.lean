/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Dualizing.Gorenstein
import StacksCheckRecall

@[expose] public section

open CategoryTheory
open DerivedCategory.DerivedTensor.Right.Monoidal

noncomputable section

universe u

/- Lemma 47.21.4 (1): A Noetherian commutative ring with a dualizing complex is
Gorenstein if and only if that complex is tensor-invertible in its derived category. -/

/- Lemma 47.21.4 (2): At every prime of a Noetherian commutative ring carrying a
dualizing complex, the local ring is Gorenstein if and only if the localized complex is
tensor-invertible. -/

/- Lemma 47.21.4 (3): The locus where the prime localization of a Noetherian
commutative ring with a dualizing complex is Gorenstein is open. -/

/- Lemma 47.21.4 (4): For a Gorenstein ring, existence of a dualizing complex is
equivalent to the regular module in degree zero being dualizing. -/

