/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.RelativeProj.Degree.TwistComparison

open AlgebraicGeometry CategoryTheory Opposite
open SheafOfModules.RingedSite

noncomputable section

universe u

/- Lemma 27.16.8: an associated morphism to relative projective spectrum determines a unique
graded-algebra isomorphism from the pulled-back degree-`d` twists to the integral tensor powers
of the quadruple's invertible module, compatible with the universal graded map. -/

