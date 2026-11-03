/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Completion.CohenRing
public import ReasLib.RingTheory.Completion.CohenStructure

@[expose] public section

/-!
# Power-series Presentations of Cohen Structures

@stack 032D

The core `Algebra.IsCohenStructure` package records the finite regular source
and its map to the target.  This leaf supplies the source-facing realization
of that source as a finite-variable power-series ring over a field or a Cohen
ring.
-/

universe u

open IsLocalRing

namespace IsCompleteLocalRing

end IsCompleteLocalRing
