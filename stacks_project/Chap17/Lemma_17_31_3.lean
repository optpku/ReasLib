/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.NaiveCotangent.InverseImage
import StacksCheckRecall

@[expose] public section

open CategoryTheory TopCat TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.NaiveCotangent.InverseImage

variable {X Y : TopCat.{u}} {O₁ O₂ : X.Sheaf CommRingCat.{u}}
variable (f : Y ⟶ X) (φ : O₁ ⟶ O₂)

/- Lemma 17.31.3 (08TM): inverse image preserves the naive cotangent complex. -/

end TopCat.Sheaf.NaiveCotangent.InverseImage
