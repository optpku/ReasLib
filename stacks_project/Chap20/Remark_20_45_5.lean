/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Gluing.OpenFamily.Overlap

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing

/-
Remark 20.45.5: the unique overlap isomorphisms compatible with an open-family gluing datum
satisfy the cocycle condition.  Restriction to a smaller overlap is owned once by
`OpenFamily.restrictOverlapIso`, including the direct-versus-iterated restriction transports.
-/

end
