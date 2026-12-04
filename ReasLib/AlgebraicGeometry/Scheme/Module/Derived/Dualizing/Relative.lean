/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Monoidal.Mon
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Perfect.Relative
public import ReasLib.CategoryTheory.Monoidal.Closed.Functoriality

/-!
# Derived-category tools for relative dualizing complexes

This module re-exports derived pullback and pushforward of modules on ringed
spaces and relative perfectness for flat, locally finitely presented scheme
morphisms. It also exposes closed immersions, categorical diagonals, monoid objects,
and the two-variable functoriality of internal Hom.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDualizingComplex

end AlgebraicGeometry.Scheme.RelativeDualizingComplex

namespace AlgebraicGeometry.Scheme

namespace RelativeDualizingComplex

end RelativeDualizingComplex

end AlgebraicGeometry.Scheme
