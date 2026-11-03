/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.FlatPullback

/-! # Flat pullback on Chow groups of algebraic spaces -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ChowGroup

variable {S : Scheme.{u}} {B X Y : AlgebraicSpace S}
   [IsQuasiSeparated B]
  (pY : Y ⟶ B) [QuasiSeparated pY] [LocallyOfFiniteType pY]
  (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
  (δ : Points B → ℤ) 
  (f : X ⟶ Y) (r : ℕ) [Flat f] 
  (hf : f ≫ pY = pX) (k : ℤ)

end AlgebraicGeometry.AlgebraicSpace.ChowGroup

namespace AlgebraicGeometry.AlgebraicSpace.Hom

end AlgebraicGeometry.AlgebraicSpace.Hom
