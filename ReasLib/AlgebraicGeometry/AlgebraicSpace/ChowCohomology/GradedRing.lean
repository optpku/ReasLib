/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowCohomology.Operational
public import Mathlib.Algebra.DirectSum.Ring

/-! # The graded ring of operational Chow classes -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.OperationalChow

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
   [IsQuasiSeparated B]
  (δ : Points B → ℤ) 
  (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]

namespace Graded

end Graded

namespace Graded

end Graded

end AlgebraicGeometry.AlgebraicSpace.OperationalChow
