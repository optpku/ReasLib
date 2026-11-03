/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.RelativeHom.GraphOpenImmersion

/-!
# Lemma 99.12.2

Under the standing hypotheses of Lemma 99.12.1, the graph transformation
`Mor_B(Z, X) ⟶ Hilb_{Z ×_B X / B}` is representable by open immersions.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

/- Lemma 99.12.2: under the standing hypotheses of Lemma 99.12.1, the graph
transformation is representable by open immersions. -/

