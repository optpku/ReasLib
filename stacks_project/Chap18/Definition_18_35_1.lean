/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.NaiveCotangent
import StacksCheckRecall

@[expose] public section

open SheafOfModules.RingedSite

/- Definition 18.35.1: the naive cotangent complex of a morphism of ring sheaves is the
two-term complex of the canonical polynomial presentation, with the conormal map as differential.
The site-generic construction is owned by ReasLib. -/

