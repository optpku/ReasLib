/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Presentation.Iso.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Triangle Isomorphisms from Homotopy-Limit Presentations

A compatible isomorphism of presentations canonically identifies the corresponding Milnor
triangles.  The forward and inverse components are exposed for downstream rewriting; the
product component directly reuses `ProductCone.mapIso`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

noncomputable section

universe u v

namespace CategoryTheory.HomotopyLimit.Presentation.Iso

open SequentialInverseSystem.Milnor

variable {D : Type u} [Category.{v} D] [Limits.HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

end CategoryTheory.HomotopyLimit.Presentation.Iso
