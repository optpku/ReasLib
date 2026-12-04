/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Pushforward.Perfect
public import ReasLib.CategoryTheory.Monoidal.Closed.Duality

/-!
# Duality and perfect pushforward

This module re-exports derived pullback for modules on ringed spaces and
the interfaces for perfect pushforward on schemes. It also exports
canonical duality in closed monoidal categories, including the internal
Hom into the tensor unit and the evaluation and bidual comparison maps.
-/

@[expose] public section

open CategoryTheory
open scoped CartesianClosed

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

end AlgebraicGeometry.Scheme.ModuleDerived
