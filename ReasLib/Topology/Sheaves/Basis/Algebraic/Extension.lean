/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Topology.Sheaves.Sheaf
public import ReasLib.Topology.Sheaves.Basis.Algebraic.Comparison
public import ReasLib.Topology.Sheaves.Basis.Extension

/-!
# Extension of algebraic sheaves from a topological basis

Concrete extension data is owned by `BasisSiteSheaf.extend`.  This module records the invariant
existence-and-uniqueness statement for the source-style algebraic basis-sheaf predicate.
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

end AlgebraicBasisSheaf
