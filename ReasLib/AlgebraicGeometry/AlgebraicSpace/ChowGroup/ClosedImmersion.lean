/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.ProperPushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Proper.ClosedImmersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Subspace

/-! # Chow pushforward from an explicit closed subspace -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Hom

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
   [IsQuasiSeparated B]
  (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
  (δ : Points B → ℤ) 
  (W : ClosedSubspace X) (k : ℤ)
  [QuasiSeparated (W.ι ≫ f)] [LocallyOfFiniteType (W.ι ≫ f)]

end AlgebraicGeometry.AlgebraicSpace.Hom
