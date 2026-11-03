/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.PuncturedSpectrum.Picard.SerreDepth
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory CategoryTheory.Limits

noncomputable section

universe u

/- Remark 52.27.2: the Picard-neighborhood extension conclusion of Lemma 52.27.1
holds for a Noetherian local ring with a dualizing complex when the finiteness
hypotheses are replaced by either the stated Serre/minimal-prime condition or the
primewise depth-dimension condition, while retaining `f`-adic completeness and the
vanishing of third local cohomology of `A / fA`. -/

