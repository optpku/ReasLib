/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.FirstChernChow
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.FlatPullback
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowGroup.ProperPushforward

/-! Flat pullback, powers of first Chern intersection, and proper pushforward.
These maps make sense for the displayed geometry. Bijectivity is deliberately
not asserted for an arbitrary flat morphism or arbitrary invertible H.
-/
@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.AlgebraicSpace.Hom
open scoped BigOperators
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ProjectiveFormulaMap

variable {S : Scheme.{u}} {B X P : AlgebraicSpace S}
     [IsQuasiSeparated B]
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) 
    (π : P ⟶ X) [QuasiSeparated (π ≫ f)] [LocallyOfFiniteType (π ≫ f)]
    (q : ℕ) [Flat π] 

end AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ProjectiveFormulaMap
