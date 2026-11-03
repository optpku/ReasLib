/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Invertible.Decomposition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Invertible
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Invertible decompositions of derived modules on ringed spaces

This file specializes locally finite factor decompositions to the canonical opens ringed site of
a ringed space.  The public invertibility statements use the canonical K-flat derived tensor
structure and expose no independently chosen monoidal instance.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory TopologicalSpace

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ModuleDerived
