/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.DualizingModule
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Koszul.PrincipalOpen
public import ReasLib.AlgebraicGeometry.Scheme.Module.Dualizing
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Modification
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ProperDualizingComplex.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Normal.Connected
public import ReasLib.RingTheory.Normal.Local
public import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Duality inputs for normal surfaces

This module brings together dualizing modules and relative dualizing complexes
with scheme modifications and Koszul complexes on principal opens. It also
re-exports results on normal local rings and connected normal schemes, together
with Krull dimension.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.RingedSpace.ModuleDerived.Koszul
open AlgebraicGeometry.Scheme.Hom.NormalizedDualizingComplex

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.IsDualizingModule

end AlgebraicGeometry.Scheme.IsDualizingModule
