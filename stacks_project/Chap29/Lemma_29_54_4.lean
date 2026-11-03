/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Normalization.Stalk.FiniteComponents

open AlgebraicGeometry
open scoped AlgebraicGeometry

noncomputable section

universe u

/- Lemma 29.54.4
If every quasi-compact open of a scheme has finitely many irreducible
components, then at every point the normalization pushforward stalk is
canonically isomorphic as a local-ring algebra to the integral closure in the
total quotient ring of the reduced local ring.
-/

