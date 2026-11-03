/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.RepresentablePresheaf.RelativelyRepresentable
import StacksCheckRecall

@[expose] public section

namespace CategoryTheory

open Limits

universe v u

variable {C : Type u} [Category.{v} C] [HasBinaryProducts C] [HasPullbacks C]
variable (F : Cᵒᵖ ⥤ Type v)

/- Lemma 4.8.4: relative representability of a presheaf diagonal, relative representability of
all representable sections, and representability of all pairwise section pullbacks are
equivalent. -/

end CategoryTheory
