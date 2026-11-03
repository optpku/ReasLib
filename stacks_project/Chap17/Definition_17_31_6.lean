/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NaiveCotangent
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry

/- Definition 17.31.6 (08TN): the naive cotangent complex `NL[f]` of a morphism of ringed spaces is the
opens-site specialization of the canonical ringed-site construction. -/

#check @RingedSpace.inverseImageStructureSheafUnder

