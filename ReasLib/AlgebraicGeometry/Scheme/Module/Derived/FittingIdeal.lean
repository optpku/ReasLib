/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import ReasLib.Algebra.Homology.DerivedCategory.FittingIdeal
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.PseudoCoherent.Pullback
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.FiniteType

/-!
# Fitting ideals of complexes on schemes

This module collects the algebraic construction of Fitting ideals in the
derived category, sections and pullback of pseudo-coherent complexes, and
finite-type ideal sheaves. These are the local algebra and sheaf operations
used to study Fitting ideals of complexes on schemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.ModuleDerived

variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.ModuleDerived
