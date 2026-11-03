/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Presheaf.Cech.Ordered
import StacksCheckRecall

/-! @stack 01FI -/

@[expose] public section

open CategoryTheory Opposite TopCat.Presheaf TopologicalSpace
open TopCat.Presheaf.Cech

noncomputable section

universe u v

variable {X : TopCat.{u}} {ι : Type v} [LinearOrder ι]

/-!
Definition 20.23.2 (01FI) is a recall of the canonical ordered Cech complex owner.  The cover
equality from the textbook is background data for later augmentation statements; the complex
construction itself only uses the indexed family, its linear order, and the presheaf.

The root-level names below are temporary source-facing bridges for older Chapter 20 files.  New
code should use `TopCat.Presheaf.Cech.Ordered.complex` and `complexOfOrder` directly.
-/

/- Definition 20.23.2 (01FI): the ordered Cech complex owner. -/

end

end
