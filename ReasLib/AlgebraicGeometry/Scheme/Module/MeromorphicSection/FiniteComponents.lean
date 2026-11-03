/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.LocallyRingedSpace.Module.MeromorphicSection
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.Scheme.MeromorphicFunction.FiniteComponents
public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-!
# Meromorphic sections on schemes with locally finite components

Meromorphic sections of a quasi-coherent module can be described as a locally finite sum, or
equivalently a product, of direct images of the module stalks at generic points.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open SheafOfModules.RingedSite
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry

variable (X : Scheme.{u})

end AlgebraicGeometry
