/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Triangulated.TStructure.TruncGE.Sequence

@[expose] public section

/-!
# Functoriality of Sequential Lower Truncations

This file packages an antitone lower-truncation sequence as a functor of the
object being truncated and exposes the componentwise computation API.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Pretriangulated

universe v u

namespace CategoryTheory.Triangulated.TStructure.TruncGE.Sequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

noncomputable section

end

end CategoryTheory.Triangulated.TStructure.TruncGE.Sequence
