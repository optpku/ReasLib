/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Topology.Sheaf.ExtensionByInitial.Basic
public import ReasLib.CategoryTheory.Sites.ConstantSheaf.Integer
public import Mathlib.Topology.Sheaves.AddCommGrpCat

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopCat TopologicalSpace
open TopCat.Opens.Subspace

noncomputable section

universe u

namespace TopCat.Sheaf.ExtensionByInitial.AddCommGrp

variable {X : TopCat.{u}}
variable [HasWeakSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]

end TopCat.Sheaf.ExtensionByInitial.AddCommGrp

end

end
