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

/- Definition 17.31.1 (08TJ): for sheaves of commutative rings on a topological space, the naive
cotangent complex is the canonical two-term conormal complex.  The ringed-site owner is already
more general and specializes directly to the opens site. -/

