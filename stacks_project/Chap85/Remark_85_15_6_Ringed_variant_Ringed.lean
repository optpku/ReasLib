/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Localization.Family
import StacksCheckRecall

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe ι u v w z

/- Remark 85.15.6 (Ringed variant): restriction and gluing give the product
decomposition of module sheaves on a ringed family localization. -/

