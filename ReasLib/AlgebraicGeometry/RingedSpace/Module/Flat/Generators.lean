/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Flat.Generators
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Flat
public import ReasLib.Topology.Opens.Instances

/-!
# Flat localized generators for module sheaves on ringed spaces

The generic ringed-site generators specialize to the opens site of a ringed space. This leaf owns
the short geometric names used by resolutions and derived constructions.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.Modules

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.Modules
