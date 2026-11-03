/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.OpenSubspace
public import ReasLib.CategoryTheory.DerivedCategory.Ext
import Mathlib.Tactic.CrossRefAttribute

/-!
# Gluing data on a family of opens

An `OpenFamily` records local derived modules and coherent restriction isomorphisms.  A
`Realization` bundles the local identifications of one ambient object with their compatibility
law, while `Realizes` is the proposition that such data exists.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped DerivedExt

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing

open OpenSubspace.Restriction

namespace OpenFamily

variable {X : RingedSpace.{u}} {𝓑 : Set (Opens X.carrier)}

end OpenFamily

end AlgebraicGeometry.RingedSpace.ModuleDerived.Gluing

end
