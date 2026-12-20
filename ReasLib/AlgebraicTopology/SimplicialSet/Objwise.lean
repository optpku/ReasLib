/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import ReasLib.CategoryTheory.Functor.Objwise
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Objectwise properties of simplicial sets

This file connects the standard finiteness and nonemptiness notions for simplicial sets to the
generic objectwise functor properties used by indexed limits and colimits.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.MonoidalCategory
open scoped Simplicial

universe u

namespace SSet

namespace Finite

/-- A finite simplicial set is objectwise finite. -/
@[stacks 017E "finite simplicial sets are objectwise finite"]
instance (priority := 100) objFinite (U : SSet.{u}) [U.Finite] : U.ObjFinite :=
  ⟨fun _ ↦ inferInstance⟩

end Finite

namespace ObjFinite

end ObjFinite

namespace Nonempty

end Nonempty

end SSet
