/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Completion.CoefficientField
public import ReasLib.RingTheory.Completion.LocalRing
public import ReasLib.RingTheory.RegularLocalRing.Parameters

@[expose] public section

/-!
# Power-Series Presentations of Complete Regular Local Rings

The two theorem owners in this leaf retain the finite variable type as
`MvPowerSeries σ _`; a `Fin d` presentation is only a consumer-side reindexing.

@stack 0C0S
@stack 0C35
-/

universe u v

open IsLocalRing

namespace IsRegularLocalRing

namespace MvPowerSeries

end MvPowerSeries

end IsRegularLocalRing

