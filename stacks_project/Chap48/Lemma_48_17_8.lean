/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import ReasLib.AlgebraicGeometry.Scheme.Compactification.UpperShriek.Duality
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Over
open RingedSite.Hom.DerivedAdjunction RingedSpace.ModuleDerived.KFlat

universe u

/- Lemma 48.17.8: for a finite-type separated morphism `f : X ⟶ Y`, a
dualizing complex `K`, and a bounded-below coherent complex `M`, the canonical
morphism `f⁺!M ⟶ Rℋom(Lf^*Rℋom(M, K), f⁺!K)` is invertible. -/

