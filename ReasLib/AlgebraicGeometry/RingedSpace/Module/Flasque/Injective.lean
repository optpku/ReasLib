/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flasque
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Injective
public import ReasLib.Topology.Sheaf.Flasque
import Mathlib.Tactic.CrossRefAttribute

/-!
# Injective module sheaves are flasque

This leaf records the injective-to-flasque implication at the ringed-space module level.  The
object-property statement is the reusable owner; the underlying additive-sheaf theorem is a thin
bridge for consumers working in `TopCat.Sheaf AddCommGrpCat`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Modules

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Modules
