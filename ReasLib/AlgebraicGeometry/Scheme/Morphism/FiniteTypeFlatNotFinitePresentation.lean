/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.BaseChange
public import ReasLib.AlgebraicGeometry.ProjectiveSpace.Hypersurface
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FinitePresentation

/-!
# Imports for flat morphisms of finite type and finite presentation

This module re-exports flatness, properness, and finite presentation for scheme
morphisms. It also exports ideal-sheaf subschemes, the over category, and the
modules on projective-space base change and hypersurfaces.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

namespace ProperFlatCounterexample

end ProperFlatCounterexample

end AlgebraicGeometry
