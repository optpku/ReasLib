/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Kunneth.GlobalSections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.CohomologyIn
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation
public import ReasLib.CategoryTheory.Monoidal.Closed.Functoriality
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Functorial

/-!
# Derived sections and flat pullback

This module collects the global-sections Künneth interface together with
flatness, finite presentation, perfectness, and quasi-coherent cohomology.
It also re-exports two-variable internal Hom functoriality and sequential
homotopy colimits of functors.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.FlatPullbackSections

open RingedSpace.ModuleDerived CategoryTheory.HomotopyColimit

end AlgebraicGeometry.Scheme.FlatPullbackSections
