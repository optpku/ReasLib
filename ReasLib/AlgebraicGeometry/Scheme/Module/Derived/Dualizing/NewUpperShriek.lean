/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.Monoidal.RightInternalHom.Dual
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteType.Noetherian
public import ReasLib.AlgebraicGeometry.Scheme.FiniteTypeOver
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Duality
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Dualizing.Uniqueness
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.NormalizedDualizing.Relative

/-!
# Derived-category tools for exceptional inverse image

This module re-exports derived pullback, bounded derived categories with prescribed
cohomology, and duals defined by internal Hom. The scheme imports bring together
finite-type morphisms over Noetherian schemes, duality and uniqueness for dualizing
complexes, and relative normalization along finite-type morphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open DerivedCategory.TStructure
open scoped DerivedCategory.CohomologyIn

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom.NewUpperShriek

end AlgebraicGeometry.Scheme.Hom.NewUpperShriek
