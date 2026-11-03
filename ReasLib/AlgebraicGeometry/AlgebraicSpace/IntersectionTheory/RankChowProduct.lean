/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.QuotientProduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CycleGroup.Localization
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.IntersectionTheory.FirstChernChow
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.RankLocus
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Monomorphism
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.Openness
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Composition
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FiniteType.Composition

/-!
# Chow groups of clopen rank decompositions

Restriction to the clopen rank loci identifies cycles and Chow groups with
the products of their rank components. Gluing reads the coefficient in the
unique rank component of each point. Rational boundaries restrict to rank
loci and glue along locally finite families of integral closed supports.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open AlgebraicGeometry.AlgebraicSpace.Modules
open Function Set TopologicalSpace

noncomputable section
universe u

namespace AlgebraicGeometry.AlgebraicSpace.IntersectionTheory

variable {S : Scheme.{u}} {B X : AlgebraicSpace S}

variable (f : X ⟶ B) [LocallyOfFiniteType f] (δ : Points B → ℤ) (k : ℤ)

variable  [IsQuasiSeparated B]
    [QuasiSeparated f] 

end AlgebraicGeometry.AlgebraicSpace.IntersectionTheory
