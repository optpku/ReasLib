/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.LocallyShiftedSingle

@[expose] public section

open CategoryTheory DerivedCategory TopologicalSpace

universe u

#check (LocallyConstant.fiberClopen :
  ∀ {X : Type u} [TopologicalSpace X], LocallyConstant X ℕ → ℕ → Clopens X)

