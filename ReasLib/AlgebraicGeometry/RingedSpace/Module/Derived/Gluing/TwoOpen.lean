/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace
import Mathlib.Tactic.CrossRefAttribute

/-!
# Gluing derived modules over two opens

This leaf owns the restriction coherence used to glue derived modules over a two-open cover.
The opens and ambient target are inferred from the local objects and morphisms whenever their
types determine them.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing.TwoOpen

open OpenSubspace.Restriction

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing.TwoOpen

end
