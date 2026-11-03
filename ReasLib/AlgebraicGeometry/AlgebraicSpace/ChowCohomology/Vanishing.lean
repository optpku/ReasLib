/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowCohomology.Operational
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.Fundamental

/-! # Vanishing of operational Chow classes -/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
   [IsQuasiSeparated B]
  (δ : Points B → ℤ) 
  (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]

namespace OperationalChow

end OperationalChow

end AlgebraicGeometry.AlgebraicSpace
