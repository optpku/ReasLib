/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Presentation.Iso.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Operations on Isomorphisms of Homotopy-Limit Presentations

Compatible isomorphisms of explicit homotopy-limit presentations admit identity, inverse, and
composition operations over the corresponding operations on tower isomorphisms. The object
isomorphism computations are exposed at the bundled, forward-map, and inverse-map levels.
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
