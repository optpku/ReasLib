/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Presentation.Iso
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Presentation.Transport.Object
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Presentation.Transport.Tower
import Mathlib.Tactic.CrossRefAttribute

/-!
# Compatible Isomorphisms from Transported Homotopy-Limit Presentations

Object and tower transport do more than preserve the homotopy-limit predicate: they produce
canonical compatible isomorphisms of presentations.  These builders expose the common
`Presentation.Iso` interface, hence also its stage and triangle APIs.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

universe u v

namespace CategoryTheory.HomotopyLimit

open SequentialInverseSystem.Milnor

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace Presentation.ObjectIso

end Presentation.ObjectIso

namespace Presentation.TowerIso

end Presentation.TowerIso

end CategoryTheory.HomotopyLimit
