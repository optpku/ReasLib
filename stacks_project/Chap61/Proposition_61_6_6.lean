/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.RingHom.IndZariski.Refinement
import StacksCheckRecall

/-!
# Proposition 61.6.6

A ring map that identifies local rings admits a faithfully flat ind-Zariski
extension whose composite is ind-Zariski.
-/

@[expose] public section

universe u

open Algebra.WLocalHull

/- Proposition 61.6.6: a ring map identifying local rings admits a faithfully
flat ind-Zariski extension whose composite is ind-Zariski. -/

