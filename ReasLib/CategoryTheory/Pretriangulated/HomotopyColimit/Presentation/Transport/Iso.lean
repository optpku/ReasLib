/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Transport.Object
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Transport.Diagram
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Iso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Compatible Isomorphisms from Transported Homotopy-Colimit Presentations

Object and diagram transport canonically produce compatible `Presentation.Iso` data, exposing
the common stage, cocone, and triangle APIs of presentation isomorphisms.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

universe u v

namespace CategoryTheory.HomotopyColimit

open Limits.Sequential

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

namespace Presentation.ObjectIso

end Presentation.ObjectIso

namespace Presentation.DiagramIso

namespace Selected

end Selected

end Presentation.DiagramIso

end CategoryTheory.HomotopyColimit
