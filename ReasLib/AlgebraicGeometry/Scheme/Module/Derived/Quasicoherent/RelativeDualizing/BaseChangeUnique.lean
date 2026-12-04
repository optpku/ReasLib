/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.RelativeDualizing.ProperFlat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Relative.BaseChange
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Relative.Uniqueness

/-!
# Base change and uniqueness tools for relative dualizing complexes

This module gathers the relative dualizing interfaces for proper flat morphisms and
the derived pullback–pushforward comparison for base change. It also re-exports
base change tools for relatively perfect complexes and the homothety map from the
structure sheaf to the derived endomorphisms of a relative dualizing complex.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.RingedSpace.ModuleDerived.KFlat
open CategoryTheory.MonoidalCategory
open RingedSite.Hom

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.RelativeDualizingComplex

end AlgebraicGeometry.Scheme.RelativeDualizingComplex
