/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Cohomology
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Underlying
import Mathlib.Tactic.CrossRefAttribute

/-!
# Cohomology presheaves of derived pushforwards on ringed spaces

The canonical presheaf is obtained by restricting the ringed-site cohomology presheaf along the
opens-site morphism.  Its comparison with open hypercohomology is explicit: these two models are
canonically isomorphic, but are not treated as definitionally equal.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Pushforward.Cohomology

variable {X Y : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived.Pushforward.Cohomology

end
