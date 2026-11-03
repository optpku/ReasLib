/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.DeRham
public import ReasLib.Topology.Sheaves.Ring.Definition
import Mathlib.Tactic.CrossRefAttribute

/-!
# Relative de Rham complexes on a topological space

This file specializes the arbitrary ringed-site construction to morphisms of commutative ring
sheaves on one topological space.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.DeRham

variable {X : TopCat.{u}} {O₁ O₂ : X.Sheaf CommRingCat.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat]
variable [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat]

end TopCat.Sheaf.DeRham
