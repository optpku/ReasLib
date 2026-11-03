/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Local
public import ReasLib.RingTheory.Sequence.Koszul.Regularity
import Mathlib.Tactic.CrossRefAttribute

/-!
# Koszul regularity of relative complete-intersection relations

The displayed relations in a naive polynomial presentation of a relative
global complete intersection form a Koszul-regular finite family.

@stack 07D2
-/

@[expose] public section

universe u

open RingTheory.Sequence

namespace Algebra.Presentation.IsRelativeGlobalCompleteIntersection

variable {R : Type u} [CommRing R]

end Algebra.Presentation.IsRelativeGlobalCompleteIntersection
