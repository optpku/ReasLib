/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Topology.Limit
public import ReasLib.CategoryTheory.InverseSystem.OrderDual.ModuleCat.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Topology on limits of module inverse systems

An order-dual inverse system of modules has a canonical limit topology when every stage is
discrete. The topology and its neighborhood filters are explicit data, so downstream statements
do not need a local topological-space instance on the limit carrier.
-/

@[expose] public section

open CategoryTheory.Limits
open TopologicalSpace

noncomputable section

universe uI vI uR

namespace CategoryTheory.OrderDualInverseSystem

variable {I : Type uI} [Preorder I]
variable {R : Type uR} [Ring R]

/-- The kernel of the canonical projection from an inverse limit to stage `i`. -/
@[stacks 0GYM "projection kernel in a module inverse limit"]
abbrev limitKernel (F : OrderDualInverseSystem I (ModuleCat.{vI} R)) [HasLimit F] (i : I) :
    Submodule R (limit F : ModuleCat.{vI} R) :=
  Functor.limitKernel F (OrderDual.toDual i)

end CategoryTheory.OrderDualInverseSystem
