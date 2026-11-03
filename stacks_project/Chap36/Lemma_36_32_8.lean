/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.StructureSheaf.FiniteEtale

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

noncomputable section

universe u

/- Lemma 36.32.8: near a point whose fibre is geometrically reduced, the derived
pushforward `Rf_*𝒪_X` decomposes as its finite étale degree-zero algebra and a perfect
summand of Tor amplitude in `[1, ∞)`. -/

