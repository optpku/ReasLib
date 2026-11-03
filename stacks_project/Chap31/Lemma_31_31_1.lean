/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.ClosedSubscheme
import StacksCheckRecall

open CategoryTheory CategoryTheory.Limits
open SheafOfModules.RingedSite

noncomputable section

universe u

/- Lemma 31.31.1: A closed subscheme of a quasi-compact relative projective spectrum is the
relative projective spectrum of the quotient by the kernel of the canonical map to the
pushed-forward restricted twists. -/

