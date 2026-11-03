/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.BivariantClass
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ClosedSubspace.ZeroSection.Pullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.RefinedGysin
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.ProperPushforward
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.InvertiblePullback

/-!
# Zero-scheme Gysin as a bivariant class

A section of an invertible module on a good algebraic space over a base with
a dimension function determines a degree-one bivariant class. Its cap maps
are refined Gysin along the pulled-back section, transported to each displayed
cartesian base change of its zero scheme.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.BivariantClass

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
   [IsQuasiSeparated B]
variable (δ : Points B → ℤ) 
variable (pX : X ⟶ B) [QuasiSeparated pX] [LocallyOfFiniteType pX]

end AlgebraicGeometry.AlgebraicSpace.BivariantClass
