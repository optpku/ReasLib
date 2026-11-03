/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.HigherDirectImage
import StacksCheckRecall

@[expose] public section

open CategoryTheory

/- 21.2.0.7 (071I): the higher direct image of a module sheaf is computed by applying module
pushforward to a chosen injective resolution and taking homology. -/

/- The functor and object owners used by the comparison. -/

