/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.RefinedGysin
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.FlatPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.ZeroSection.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.Flat.BaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Morphism.RelativeDimension.BaseChange

/-! # Flat pullback and refined Gysin homomorphisms -/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ChowGroup.RefinedGysin

variable {S : Scheme.{u}} {B X X' : AlgebraicSpace S}
   [IsQuasiSeparated B]
  (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]
  (pX' : X' ⟶ B) [QuasiSeparated pX'] [LocallyOfFiniteType pX']
  (δ : Points B → ℤ) 
  (f : X' ⟶ X) (r : ℕ) [Flat f] 
  (hf : f ≫ pX = pX')   

end AlgebraicGeometry.AlgebraicSpace.ChowGroup.RefinedGysin

namespace AlgebraicGeometry.AlgebraicSpace.Hom

end AlgebraicGeometry.AlgebraicSpace.Hom
