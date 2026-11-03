/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.InheritedPrecoverage.Projection
public import ReasLib.CategoryTheory.Fibered.InheritedTopology
public import ReasLib.CategoryTheory.Sites.Topos.Cocontinuous
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection from an inherited topology

This file passes the precoverage-first projection API to generated Grothendieck topologies.
The general owner uses an arbitrary precoverage; the `Functor.inheritedTopology` namespace
records the canonical specialization to `J.toPrecoverage`.
-/

@[expose] public section

universe uC vC uS vS

namespace CategoryTheory

namespace Precoverage.StronglyCartesianLift.Projection

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

end Precoverage.StronglyCartesianLift.Projection

namespace Functor.inheritedTopology

variable {C : Type uC} [Category.{vC} C]
variable {S : Type uS} [Category.{vS} S]

end Functor.inheritedTopology

end CategoryTheory
