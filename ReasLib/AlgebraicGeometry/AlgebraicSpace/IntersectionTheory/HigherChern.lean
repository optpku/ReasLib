/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.TautologicalDescent
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ProjectiveFormulaMap
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.RankChowProduct

/-! Constant-rank Chern caps from the actual projectivization and tautological line. -/
@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.AlgebraicSpace.Hom
open scoped BigOperators
noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.HigherChern
variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
     [IsQuasiSeparated B]
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) 

variable (q : ℕ) 

end HigherChern

namespace ConstantRankChern
open HigherChern
variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
     [IsQuasiSeparated B]
    (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
    (δ : Points B → ℤ) 

end ConstantRankChern
end AlgebraicGeometry.AlgebraicSpace.IntersectionTheory
