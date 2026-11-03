/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Tensor
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Monoidal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic

@[expose] public section

/-!
# Derived tensor products of modules on ringed spaces

This file assembles the K-flat localization model of the derived category from the canonical
tensor-totalization instances on `Modules X`. Concrete monoidal data require the three explicit
proof boundaries in `ModuleDerived.KFlat`; placeholder proofs of those facts are intentionally not
installed as instances because localization uses them to choose functor and inverse data.
-/

open AlgebraicGeometry
open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

namespace KFlat

end KFlat

section Inference

variable (X : RingedSpace.{u})

end Inference

end AlgebraicGeometry.RingedSpace.ModuleDerived
