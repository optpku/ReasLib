/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.RestrictToScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Quasicoherent.RestrictedPushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Comparison
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.QuasiCompact.Representable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Separation.Representable
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Derived pushforward for represented algebraic spaces

The canonical étale-to-Zariski equivalence on derived quasi-coherent categories
commutes with derived pushforward along quasi-compact, quasi-separated morphisms.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.AlgebraicSpace.DerivedQCoh

end AlgebraicGeometry.AlgebraicSpace.DerivedQCoh
