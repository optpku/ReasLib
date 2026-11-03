/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Abelian.HomologicalDimension.Uniform
public import ReasLib.RingTheory.GlobalDimension.Basic

@[expose] public section

/-!
# Injective Consequences of Global Dimension

A ring-level global-dimension bound is defined projectively, but it controls the injective
dimension of every module and every higher extension group as well.
-/

open CategoryTheory

universe u v

namespace HasGlobalDimensionLE

variable {R : Type u} [Ring R] {n : ℕ}

end HasGlobalDimensionLE

