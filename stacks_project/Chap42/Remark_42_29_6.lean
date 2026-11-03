/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import StacksCheckRecall
import ReasLib.AlgebraicGeometry.ChowGroup.Gysin.TrivialRestriction

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S X : Scheme.{u}} (p : X ⟶ S) [UniversallyCatenary S]
  [LocallyOfFiniteType p] (δ : S → ℤ) [IsDimensionFunction δ]
  (ℒ : X.Modules)  (s : ℒ.sections)
   (k : ℤ)

/- Remark 42.29.6: If `ℒ` restricts trivially to its zero scheme `Z(s)`, there is a
canonical additive map from degree-`k + 1` cycles on `X` to degree-`k` cycles on `Z(s)`
which sends each integral generator contained in `Z(s)` to zero. -/

end AlgebraicGeometry.Scheme.Modules
