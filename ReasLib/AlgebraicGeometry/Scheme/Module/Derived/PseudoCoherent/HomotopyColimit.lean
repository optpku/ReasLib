/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyColimit.Presentation.Definition

/-!
# Homotopy colimits and pseudo-coherence for schemes

This module re-exports schemes, the derived-category t-structure, and the
framework for perfect and pseudo-coherent derived modules on ringed spaces.
It also exports presentations of sequential homotopy colimits by a chosen
coproduct and a distinguished telescope triangle.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.TStructure

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

end AlgebraicGeometry.Scheme.ModuleDerived
