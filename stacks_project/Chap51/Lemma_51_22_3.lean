/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Blowup.CartierTwist
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry
open SheafOfModules.RingedSite.IdealSheaf

universe u

/- Lemma 51.22.3: for a coherent module on a blowup, annihilation by the
exceptional ideal power is equivalent to vanishing of the canonical negative twist map. -/

