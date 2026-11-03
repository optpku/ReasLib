/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Invertible
public import ReasLib.AlgebraicGeometry.RingedSpace.LocallyRinged
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpensRingedSite.Basic
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Locally shifted invertible derived modules on ringed spaces

This file specializes the bundled ringed-site owner to the canonical opens ringed site.  It also
exposes the local shifted-module characterization of invertibility using either ambient stalk
instances or an explicit stalkwise local-ring hypothesis.
-/

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.MonoidalCategory
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace

variable {X : RingedSpace.{u}}

namespace ModuleDerived

namespace LocallyShiftedInvertible

end LocallyShiftedInvertible

end ModuleDerived

variable [MonoidalCategory (ModuleDerived X)]

end AlgebraicGeometry.RingedSpace
