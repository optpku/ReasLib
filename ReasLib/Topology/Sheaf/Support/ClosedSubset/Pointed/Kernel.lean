/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.CategoryTheory.Category.Pointed.Limits
public import ReasLib.Topology.Sheaf.Support.ClosedSubset.Kernel
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pointed sections supported on a closed subset

For pointed sheaves, vanishing means equality with the distinguished point. This file identifies
the coefficient-generic kernel inclusion with that sectionwise condition.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace

noncomputable section

universe u

namespace TopCat.Sheaf.ClosedSubset.SectionsWithSupport.Pointed

variable {X : TopCat.{u}} {Z : Set X}

/-- Remark 17.6.4 (01B0): a local section of a pointed sheaf is supported on `Z` when its
restriction to the open complement is the distinguished point. -/
@[stacks 01B0 "pointed section supported on a closed subset"]
def IsSupported
    (hZ : IsClosed Z) (F : X.Sheaf Pointed.{u}) (U : Opens X)
    (s : F.presheaf.obj (op U)) : Prop :=
  F.presheaf.map (Opens.infLELeft U (openComplement hZ)).op s =
    (F.presheaf.obj (op (U ⊓ openComplement hZ))).point

end TopCat.Sheaf.ClosedSubset.SectionsWithSupport.Pointed

end
