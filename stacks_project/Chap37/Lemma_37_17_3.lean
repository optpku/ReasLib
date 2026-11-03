/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Blowup.ExceptionalProjectiveBundle
import ReasLib.AlgebraicGeometry.Scheme.Blowup.SmoothCenter

open AlgebraicGeometry
open CategoryTheory

universe u

/- Lemma 37.17.3 (1): if a scheme and a closed center are smooth over the same base, then the
blowup in that center is smooth over the base. -/

/- Lemma 37.17.3 (2): under the same hypotheses, the exceptional divisor is smooth over the
base. -/

/- Lemma 37.17.3 (3): the canonical map from the exceptional divisor to any chosen model of
the projective bundle of the center's conormal sheaf is an isomorphism. -/

/- The canonical comparison respects the projections to the center. -/

/- Lemma 37.17.3 (4): under the same hypotheses, the pullback of the projective bundle's
tautological sheaf is canonically isomorphic to the restriction of `𝒪o_{X'}(-E)` to the
exceptional divisor. -/

