/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.OperationalFirstChern
public import Mathlib.Algebra.Group.Center

/-! # Commutation of operational first Chern classes -/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.OperationalFirstChern

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
   [IsQuasiSeparated B]
  (δ : Points B → ℤ) 
  (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]

end AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.OperationalFirstChern
