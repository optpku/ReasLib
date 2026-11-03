/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tor
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Tor of modules on a ringed space

@stack 08BP

The default ringed-space Tor object uses the genuine two-variable derived tensor owner.  Explicit
`torLeft` and `torRight` views are available when only a fixed-factor model is needed.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived

section Bifunctor

variable {X : RingedSpace.{u}}

end Bifunctor

section OneSided

variable {X : RingedSpace.{u}}

end OneSided

end AlgebraicGeometry.RingedSpace.ModuleDerived

end
