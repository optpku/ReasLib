/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sheaves.Functors
public import ReasLib.Topology.Sheaves.Basis.Algebraic.Comparison
public import Mathlib.CategoryTheory.Whiskering

/-!
# Restriction of algebraic sheaves to a topological basis

The explicit restriction functor is definitionally sectionwise restriction, complementing the
abstract inverse of the dense-subsite comparison equivalence.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace

universe u v w u1

variable {X : TopCat.{u}}
variable {C : Type v} [Category.{w} C]
variable {F : C ⥤ Type u1} [IsAlgebraicStructure C F]
variable {B : Set (Opens X)}
variable [HasLimitsOfSize.{u, u} C] [PreservesLimitsOfSize.{u, u} F]

namespace AlgebraicBasisSheaf

section

variable {D : Type v} [Category.{u} D]
variable {G : D ⥤ Type u1} [IsAlgebraicStructure D G]
variable [HasLimitsOfSize.{w, w} D] [PreservesLimitsOfSize.{w, w} G]
variable {Y Z : TopCat.{w}} (f : Y ⟶ Z)
variable {ℱ : Y.Sheaf D} {𝒢 : Z.Sheaf D}
variable {BZ : Set (Opens Z)} (hBZ : Opens.IsBasis BZ)

end

end AlgebraicBasisSheaf
