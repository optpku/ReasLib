/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Relative.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.TorIndependence.BaseChange

/-!
# Base change imports for relative dualizing complexes

This module re-exports the relative dualizing complex imports and the
derived base change framework for comparing pullback with pushforward.
It also exposes the base change imports for relatively perfect complexes
and Tor-independent squares of schemes.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open RingedSite.Hom
open AlgebraicGeometry.RingedSpace.Hom.DerivedBaseChange

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDualizingComplex

end AlgebraicGeometry.Scheme.RelativeDualizingComplex
