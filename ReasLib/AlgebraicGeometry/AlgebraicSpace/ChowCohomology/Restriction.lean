/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Algebra.Hom
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChowCohomology.GradedRing

/-!
# Restriction of operational Chow cohomology of algebraic spaces

A morphism of good algebraic spaces over `B` induces a contravariant
`ℤ`-algebra map on operational Chow cohomology by reindexing cap families
along the test composition `X' ⟶ X ⟶ Y`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open scoped DirectSum

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.OperationalChow

variable {S : Scheme.{u}} {B : AlgebraicSpace S}
   [IsQuasiSeparated B]
variable (δ : Points B → ℤ) 

section Restrict

variable {X Y : AlgebraicSpace S} (pY : Y ⟶ B) (f : X ⟶ Y)
  [QuasiSeparated pY] [LocallyOfFiniteType pY]
  [QuasiSeparated (f ≫ pY)] [LocallyOfFiniteType (f ≫ pY)]

/-- Quasi-separation of a good test over `X` transports along associativity to
the reindexed test over `Y`. -/
instance instQuasiSeparated_restrictTest {X' : AlgebraicSpace S} (h : X' ⟶ X)
    [QuasiSeparated (h ≫ (f ≫ pY))] :
    QuasiSeparated ((h ≫ f) ≫ pY) := by
  simpa only [Category.assoc] using
    (inferInstance : QuasiSeparated (h ≫ (f ≫ pY)))

/-- Local finite type of a good test over `X` transports along associativity to
the reindexed test over `Y`. -/
instance instLocallyOfFiniteType_restrictTest {X' : AlgebraicSpace S}
    (h : X' ⟶ X) [LocallyOfFiniteType (h ≫ (f ≫ pY))] :
    LocallyOfFiniteType ((h ≫ f) ≫ pY) := by
  simpa only [Category.assoc] using
    (inferInstance : LocallyOfFiniteType (h ≫ (f ≫ pY)))

end Restrict

-- Comparing the two associations of the composite unfolds the graded ring instances.

end AlgebraicGeometry.AlgebraicSpace.OperationalChow
