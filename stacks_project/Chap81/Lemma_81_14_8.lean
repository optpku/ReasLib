/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Noetherian.Compactification
import StacksCheckRecall

open CategoryTheory AlgebraicGeometry Limits

universe u

open AlgebraicGeometry.AlgebraicSpace

/- Lemma 81.14.8. A proper dense open in a Noetherian algebraic space can be
enlarged by an affine étale chart to an elementary distinguished square whose
pullback to the original open has dense image. -/

