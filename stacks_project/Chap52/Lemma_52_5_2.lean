/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.Algebra.Homology.LocalCohomology.MittagLeffler
public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.MittagLeffler

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/- Lemma 52.5.2 (1): applying local cohomology supported at the maximal ideal to a
sequential inverse system of finite modules over a Noetherian local ring gives a
Mittag-Leffler system in every degree. -/

/- Lemma 52.5.2 (2): applying positive-degree cohomology on the punctured spectrum
to a sequential inverse system of coherent modules gives a Mittag-Leffler system. -/

