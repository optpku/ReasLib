/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.HigherChern
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ProjectiveBaseChange
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowCohomology.GradedRing
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.FiniteLocallyFreePullback
public import Mathlib.Algebra.Group.Center

/-! # Operational Chern classes of modules of finite constant rank -/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.AlgebraicSpace.Hom
open scoped BigOperators

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ConstantRankChern

open HigherChern

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
   [IsQuasiSeparated B]
variable (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
variable (δ : Points B → ℤ) 
variable  (q : ℕ) 

end AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ConstantRankChern

namespace AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ConstantRankChern

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
   [IsQuasiSeparated B]
variable (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
variable (δ : Points B → ℤ) 
variable  (r : ℕ) 

end AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ConstantRankChern

namespace AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ConstantRankChern

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}
   [IsQuasiSeparated B]
variable (δ : Points B → ℤ) 
variable (f : X ⟶ B) [QuasiSeparated f] [LocallyOfFiniteType f]
variable  (r : ℕ) 

end AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.ConstantRankChern
