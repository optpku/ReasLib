/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.RingTheory.Flat.Basic
public import ReasLib.Algebra.Category.ModuleCat.SymmetricPower
public import ReasLib.AlgebraicTopology.SimplicialObject.Evaluation
public import ReasLib.CategoryTheory.Sites.CategoryHomology.Module

/-!
# Symmetric powers and category homology

This module re-exports symmetric and exterior powers of modules, flatness of modules, and
isomorphism classes of objects. It also re-exports simplicial and derived evaluation on
cosimplicial objects, along with category homology with module coefficients, defined by
left-deriving colimits of module-valued presheaves.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

noncomputable section

namespace CategoryTheory.CategoryHomology

variable {C : Type u} [Category.{v} C]

end CategoryTheory.CategoryHomology
