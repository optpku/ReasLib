/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.TorDimension.Relative
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Localization
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Localization

/-!
# Local relative Tor dimension on algebraic spaces

Finite Tor dimension over inverse-image coefficients is tested after exact restriction
to slices of the small étale site, with bounds allowed to vary over a covering.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace Modules

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

end Modules

namespace ModuleDerived

variable {S : Scheme.{u}} {X Y : AlgebraicSpace S}

end ModuleDerived

end AlgebraicGeometry.AlgebraicSpace
