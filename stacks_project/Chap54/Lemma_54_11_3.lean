/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.Completion
import StacksCheckRecall

@[expose] public section

open CategoryTheory Limits
open AlgebraicGeometry IsLocalRing

universe u

/- Lemma 54.11.3: an admissible blowup over the punctured spectrum of the
maximal-ideal completion of a Noetherian local ring descends to an admissible
blowup whose completion base-change square is cartesian. -/

