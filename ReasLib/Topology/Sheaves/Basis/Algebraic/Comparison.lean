/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Topology.Sheaves.Presheaf
public import ReasLib.Topology.Sheaves.Basis.Algebraic.Basic
public import ReasLib.Topology.Sheaves.Basis.Comparison

/-!
# Algebraic sheaves on a topological basis

This module compares basis-cover sheaves detected by an underlying `Type`-valued functor with
sheaves on the induced basis site and then with sheaves on the ambient topological space.
-/

@[expose] public section

open CategoryTheory Limits TopologicalSpace

noncomputable section

universe u v w t

variable {X : TopCat.{u}}
variable {C : Type v} [Category.{w} C]
variable {F : C ⥤ Type t} [IsAlgebraicStructure C F]
variable {B : Set (Opens X)}
variable [HasLimitsOfSize.{u, u} C] [PreservesLimitsOfSize.{u, u} F]

namespace AlgebraicBasisSheaf

end AlgebraicBasisSheaf
